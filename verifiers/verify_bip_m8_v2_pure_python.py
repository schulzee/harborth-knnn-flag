#!/usr/bin/env python3
"""
100% PURE-PYTHON STDLIB EXACT-INTEGER VERIFIER for bip_m8_pure_v2_cert.json.gz
(m = 8 2-color bipartite flag-algebra crossing bound: gamma_8^v2(0)).

Zero numpy, zero ctypes / custom C evaluator, zero floating-point constants or
operations, zero ast.Div ('/') operators, zero assert statements (uses CPython
stdlib modules only).

Verifies end-to-end in arbitrary-precision Python int / Fraction over the pinned
upstream m = 7 / m = 8 binary tables:
  1. Pinned SHA-256 digests of bip_m8_pure_v2_cert.json.gz and all 7 upstream
     binary table files (flags_bip_m8.bin, m8_bip_meta.bin, m8_bip_s6l7.bin,
     m8_bip_s2s4.bin, flags_m7.bin, m7_tier2_blocks.bin, m7_tier3_blocks.bin).
  2. Metadata consistency checks against raw flags_bip_m8.bin:
       - Exact part_id and c22 == chi4.bit_count() across ALL 357,491 flags;
       - Exact partition counts [1, 1, 211, 62266, 295012] and 0 <= sub7 < 888;
       - Independent raw-rotation s32/d32 recomputation across 5,039 stride flags
         (note: bip_m8_pure_v2_cert.json.gz has slope c = 0, so s32/d32 does not
         enter its bound).
     Scope note: catalog completeness, crossing-bit semantics, product-table
     combinatorial semantics, and the sub7 deletion-to-flags_m7.bin mapping
     remain upstream table assumptions inherited from the table generators.
  3. Exact pure-Python arbitrary-precision reconstruction & evaluation of ALL
     active m = 7 PSD cuts across all 888 bipartite m = 7 flags (from raw
     flags_m7.bin, m7_tier2_blocks.bin, m7_tier3_blocks.bin), enforcing strict
     0 <= r <= c < k coordinate bounds and exact EOF trailing-byte checks.
  4. Exact pure-Python arbitrary-precision evaluation of ALL active m = 8 PSD
     cuts across ALL 357,491 m = 8 flags (912,266,546 active entries across 34
     blocks in m8_bip_s6l7.bin & m8_bip_s2s4.bin; unsigned <IHHi unpacking plus
     explicit r <= c validation enforces strict upper-triangular bounds).
  5. Exact common-denominator minimum slack across all 357,491 flags and
     bit-for-bit exact rational identity with:
       gamma_8^v2(0) = 110372242306411920313 / 115200000000000000000
                     = 0.95809238113230139160...

Run cleanly under:
    OMP_NUM_THREADS=1 python3 -B -O -W error verifiers/verify_bip_m8_v2_pure_python.py --tables-dir ..
Optional 2-core mode:
    OMP_NUM_THREADS=1 python3 -B -O -W error verifiers/verify_bip_m8_v2_pure_python.py --tables-dir .. --jobs 2
"""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import math
import os
import struct
import time
from fractions import Fraction

BASE = os.path.dirname(os.path.abspath(__file__))
REPO_DIR = os.path.dirname(BASE)
if os.path.isfile(os.path.join(REPO_DIR, "certificates", "bip_m8_pure_v2_cert.json.gz")):
    DEFAULT_CERT = os.path.join(REPO_DIR, "certificates", "bip_m8_pure_v2_cert.json.gz")
else:
    DEFAULT_CERT = os.path.join(BASE, "bip_m8_pure_v2_cert.json.gz")

EXPECTED_NUM = 110372242306411920313
EXPECTED_DEN = 115200000000000000000

PINNED_SHA256 = {
    "bip_m8_pure_v2_cert.json.gz": "ee810428badb6e24517da76f2acbe996b934632d03d2d3ec5872411c266cab0d",
    "flags_bip_m8.bin": "104222085e265bd30309948d1e10f24ffca6b790a686dac78f7659855c61d493",
    "m8_bip_meta.bin": "bc5387ac23afa2a9e692a24c745c017b6916646556c0ef9033a1a0917e9aeaa6",
    "m8_bip_s6l7.bin": "d15070fc5956a0e016507992098c2a6289c02f19d8417be029bb355670b67fce",
    "m8_bip_s2s4.bin": "e6edbdc8fad2916b645eda04e97a962513a80bb8cd8681aa1f18e6b9ba879ece",
    "flags_m7.bin": "45ae0cd152bed2e486a99901845f4c3664b66bf27d3b6accec7db96f18be271c",
    "m7_tier2_blocks.bin": "ac3a3fbf1353cd09ee31c9b6b821794201f9e8d55bf6f6f606d25180438753d3",
    "m7_tier3_blocks.bin": "11b2fbcb13b318202f51f173dbac7d7d57e168ae9127556778567bd510d70b04",
}

PART_MAP = {(8, 0): 0, (7, 1): 1, (6, 2): 2, (5, 3): 3, (4, 4): 4}


def require(cond, msg="Verification failed"):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def is_strict_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def exact_div(a, b):
    require(b > 0 and (a % b) == 0, f"Inexact integer division: {a} // {b}")
    return a // b


def fmt_dec(num, den, digits=12):
    """Exact integer decimal truncation without float or '/'."""
    require(den > 0, "Non-positive denominator")
    sign = "-" if num < 0 else ""
    anum = -num if num < 0 else num
    scale = 10 ** digits
    scaled = (anum * scale) // den
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_ms(ns_start):
    ms = (time.monotonic_ns() - ns_start) // 1000000
    s, r = divmod(ms, 1000)
    return f"{s}.{r:03d}s"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 22)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def resolve_table_dirs(tables_dir, m7_tables_dir=None, m8_tables_dir=None):
    if m7_tables_dir is not None:
        m7_dir = os.path.abspath(m7_tables_dir)
    elif tables_dir is not None:
        m7_dir = os.path.abspath(tables_dir)
    elif os.path.isfile(os.path.join(BASE, "flags_m7.bin")):
        m7_dir = BASE
    elif os.path.isfile(os.path.join(REPO_DIR, "flags_m7.bin")):
        m7_dir = REPO_DIR
    else:
        m7_dir = os.path.dirname(REPO_DIR)

    if m8_tables_dir is not None:
        cand_m8 = os.path.abspath(m8_tables_dir)
    elif tables_dir is not None:
        cand_m8 = os.path.abspath(tables_dir)
    else:
        cand_m8 = m7_dir

    nested_m8 = os.path.join(cand_m8, "_scratch_m7_bridge")
    if os.path.isfile(os.path.join(cand_m8, "m8_bip_meta.bin")):
        m8_dir = cand_m8
    elif os.path.isfile(os.path.join(nested_m8, "m8_bip_meta.bin")):
        m8_dir = nested_m8
    else:
        m8_dir = cand_m8
    return m7_dir, m8_dir


def verify_all_sha256(cert_path, m7_dir, m8_dir, check_cert_pin=True):
    t0 = time.monotonic_ns()
    targets = [
        ("bip_m8_pure_v2_cert.json.gz", cert_path, check_cert_pin),
        ("flags_bip_m8.bin", os.path.join(m8_dir, "flags_bip_m8.bin"), True),
        ("m8_bip_meta.bin", os.path.join(m8_dir, "m8_bip_meta.bin"), True),
        ("m8_bip_s6l7.bin", os.path.join(m8_dir, "m8_bip_s6l7.bin"), True),
        ("m8_bip_s2s4.bin", os.path.join(m8_dir, "m8_bip_s2s4.bin"), True),
        ("flags_m7.bin", os.path.join(m7_dir, "flags_m7.bin"), True),
        ("m7_tier2_blocks.bin", os.path.join(m7_dir, "m7_tier2_blocks.bin"), True),
        ("m7_tier3_blocks.bin", os.path.join(m7_dir, "m7_tier3_blocks.bin"), True),
    ]
    print("=== Stage 1: SHA-256 Verification of Certificate & All 7 Upstream Binary Tables ===")
    for name, path, must_match in targets:
        require(os.path.isfile(path), f"Missing required file: {path}")
        got = sha256_file(path)
        if must_match:
            exp = PINNED_SHA256[name]
            require(got == exp, f"SHA-256 mismatch for {name}: got {got}, expected {exp}")
            status = "PIN MATCH"
        else:
            status = "COMPUTED"
        print(f"  [{status:9s}] {name:28s} = {got}")
    print(f"[PASS] Stage 1 complete ({fmt_ms(t0)}).")


def load_and_verify_metadata(m8_dir):
    t0 = time.monotonic_ns()
    meta_path = os.path.join(m8_dir, "m8_bip_meta.bin")
    flags_path = os.path.join(m8_dir, "flags_bip_m8.bin")
    print("\n=== Stage 2: Metadata Consistency Checks Against Raw flags_bip_m8.bin ===")

    # m8_bip_meta.bin layout: uint32 N8, then N8 records of (int32 part_id, c22, s32, d32, int16 sub7[8]) = 32 B
    with open(meta_path, "rb") as f:
        N8 = struct.unpack("<I", f.read(4))[0]
        raw_meta = f.read()
    require(N8 == 357491, f"Unexpected N8={N8}")
    require(len(raw_meta) == N8 * 32, f"m8_bip_meta.bin size mismatch: {len(raw_meta)} != {N8 * 32}")

    rec_sz = 144  # uint8 n0, uint8 n1, uint8 rots0[64], uint8 rots1[64], pad[6], uint64 chi4
    require(os.path.getsize(flags_path) == N8 * rec_sz, "flags_bip_m8.bin size mismatch")

    part_ids = [0] * N8
    c22s = [0] * N8
    vdiffs = [0] * N8
    sub7s = [None] * N8
    p_counts = [0, 0, 0, 0, 0]

    # Unpack all 357,491 metadata records and verify ALL 357,491 against raw flags_bip_m8.bin
    meta_unpack = struct.Struct("<iiiiHHHHHHHH").iter_unpack
    step_s32 = max(1, N8 // 5000)
    spot_set = {0, 1, 2, N8 - 1}
    for idx in range(0, N8, step_s32):
        spot_set.add(idx)

    n_spot = 0
    with open(flags_path, "rb") as ff:
        raw_flags = ff.read()
    require(len(raw_flags) == N8 * rec_sz, "Short read on flags_bip_m8.bin")

    mv_flags = memoryview(raw_flags)
    unpack_chi4 = struct.Struct("<Q").unpack_from

    for fi, rec in enumerate(meta_unpack(raw_meta)):
        pid, c22, s32, d32, u0, u1, u2, u3, u4, u5, u6, u7 = rec
        require(0 <= pid < 5, f"Invalid part_id={pid} at fi={fi}")
        require(
            u0 < 888 and u1 < 888 and u2 < 888 and u3 < 888
            and u4 < 888 and u5 < 888 and u6 < 888 and u7 < 888,
            f"sub7 out of range [0, 888) at fi={fi}",
        )
        p_counts[pid] += 1
        part_ids[fi] = pid
        c22s[fi] = c22
        vdiffs[fi] = s32 - d32
        sub7s[fi] = (u0, u1, u2, u3, u4, u5, u6, u7)

        # Verify part_id and c22 on EVERY SINGLE ONE of the 357,491 raw flag structs!
        base_off = fi * rec_sz
        n0 = raw_flags[base_off]
        n1 = raw_flags[base_off + 1]
        exp_pid = PART_MAP.get((n0, n1), -1)
        require(pid == exp_pid, f"part_id mismatch at fi={fi}: {pid} != ({n0},{n1})")
        chi4 = unpack_chi4(mv_flags, base_off + 136)[0]
        require(c22 == chi4.bit_count(), f"c22 mismatch at fi={fi}: {c22} != {chi4.bit_count()}")

        if fi in spot_set:
            s32_c = 0
            d32_c = 0
            if n0 >= 3 and n1 >= 2:
                pos1 = [[0] * n0 for _ in range(n1)]
                for j in range(n1):
                    off = base_off + 66 + j * 8
                    for k in range(n0):
                        pos1[j][raw_flags[off + k]] = k
                for a in range(n0):
                    for b in range(a + 1, n0):
                        for c in range(b + 1, n0):
                            ch = [
                                ((pos1[j][a] < pos1[j][b]) + (pos1[j][b] < pos1[j][c]) + (pos1[j][c] < pos1[j][a])) == 2
                                for j in range(n1)
                            ]
                            for u in range(n1):
                                chu = ch[u]
                                for v in range(u + 1, n1):
                                    if chu == ch[v]:
                                        s32_c += 1
                                    else:
                                        d32_c += 1
            if n1 >= 3 and n0 >= 2:
                pos0 = [[0] * n1 for _ in range(n0)]
                for i in range(n0):
                    off = base_off + 2 + i * 8
                    for k in range(n1):
                        pos0[i][raw_flags[off + k]] = k
                for a in range(n1):
                    for b in range(a + 1, n1):
                        for c in range(b + 1, n1):
                            ch = [
                                ((pos0[i][a] < pos0[i][b]) + (pos0[i][b] < pos0[i][c]) + (pos0[i][c] < pos0[i][a])) == 2
                                for i in range(n0)
                            ]
                            for u in range(n0):
                                chu = ch[u]
                                for v in range(u + 1, n0):
                                    if chu == ch[v]:
                                        s32_c += 1
                                    else:
                                        d32_c += 1
            require(s32 == s32_c and d32 == d32_c, f"s32/d32 mismatch at fi={fi}")
            n_spot += 1

    require(p_counts == [1, 1, 211, 62266, 295012], f"Unexpected partition counts: {p_counts}")
    print(f"  Verified ALL {N8:,}/{N8:,} raw flag structs (part_id, c22, sub7 in [0,888)); "
          f"partition counts = {p_counts}.")
    print(f"  Verified independent raw-rotation s32/d32 on {n_spot:,}/{n_spot:,} stride flags.")
    print(f"[PASS] Stage 2 complete ({fmt_ms(t0)}).")
    return N8, p_counts, part_ids, c22s, vdiffs, sub7s


def build_psd_matrix_scaled(kf, cuts, scale_mul):
    """Construct manifestly-PSD symmetric integer matrix scale_mul * sum_k W_k * V_k * V_k^T."""
    Z = [[0] * kf for _ in range(kf)]
    for W_i, V_i in cuts:
        require(is_strict_int(W_i) and W_i >= 1, f"Non-positive PSD weight: {W_i}")
        require(len(V_i) == kf, f"Vector length mismatch: {len(V_i)} != {kf}")
        for r in range(kf):
            vr = V_i[r]
            if vr == 0:
                continue
            wr = W_i * vr
            Zr = Z[r]
            for c in range(r, kf):
                vc = V_i[c]
                if vc != 0:
                    Zr[c] += wr * vc
    max_abs_unscaled = 0
    for r in range(kf):
        Zr = Z[r]
        for c in range(r, kf):
            v = Zr[c]
            av = -v if v < 0 else v
            if av > max_abs_unscaled:
                max_abs_unscaled = av
            sv = v * scale_mul
            Zr[c] = sv
            if c != r:
                Z[c][r] = sv
    return Z, max_abs_unscaled


def evaluate_m7_pure_python(m7_cuts_raw, m7_dir):
    t0 = time.monotonic_ns()
    print("\n=== Stage 3: Pure-Python Exact Arbitrary-Precision m = 7 Bipartite PSD Evaluation ===")

    # 1. Decode flags_m7.bin (80 bytes/flag) to build exact g2b[0..164908] -> [0..887] or -1
    flags_m7_path = os.path.join(m7_dir, "flags_m7.bin")
    with open(flags_m7_path, "rb") as f:
        raw_f7 = f.read()
    N7 = exact_div(len(raw_f7), 80)
    require(N7 == 164909, f"Unexpected N7={N7}")
    g2b = [-1] * N7
    Nb7 = 0
    for i in range(N7):
        off = i * 80 + 4
        # Bipartite (<= 2 colors) iff at least one of colors 0, 1, 2 is absent from cols[0..6]
        c0 = raw_f7[off]
        c1 = raw_f7[off + 1]
        c2 = raw_f7[off + 2]
        c3 = raw_f7[off + 3]
        c4 = raw_f7[off + 4]
        c5 = raw_f7[off + 5]
        c6 = raw_f7[off + 6]
        mask = (1 << c0) | (1 << c1) | (1 << c2) | (1 << c3) | (1 << c4) | (1 << c5) | (1 << c6)
        if mask != 7:
            g2b[i] = Nb7
            Nb7 += 1
    require(Nb7 == 888, f"Expected Nb7=888, got {Nb7}")

    # 2. Extract all 9 non-zero bipartite m=7 blocks from m7_tier2_blocks.bin & m7_tier3_blocks.bin
    m7_blocks = []  # list of (ka, norm, list_of_(bi, r_mapped, c_mapped, val))
    ent_unpack = struct.Struct("<IHHi").iter_unpack
    chunk_ents = 1000000
    chunk_bytes = chunk_ents * 12

    for fname, is_t3 in (("m7_tier2_blocks.bin", False), ("m7_tier3_blocks.bin", True)):
        p = os.path.join(m7_dir, fname)
        fsize = os.path.getsize(p)
        with open(p, "rb") as f:
            n7_hdr, nb = struct.unpack("<II", f.read(8))
            require(n7_hdr == N7, f"{fname}: n7 mismatch {n7_hdr} != {N7}")
            for _ in range(nb):
                k, nnz, norm = struct.unpack("<III", f.read(12))
                f.seek((32 + k * 48) if is_t3 else (k * 32), os.SEEK_CUR)
                bip_ents = []
                act_set = set()
                has_nz = False
                rem = nnz
                while rem > 0:
                    take = chunk_ents if rem > chunk_ents else rem
                    buf = f.read(take * 12)
                    require(len(buf) == take * 12, f"Short read in {fname}")
                    for fi, r, c, val in ent_unpack(buf):
                        if r > c or c >= k or fi >= N7:
                            raise RuntimeError(
                                f"VERIFICATION FAILED: m7 invalid entry (fi={fi}, r={r}, c={c}) for k={k}, N7={N7}"
                            )
                        bi = g2b[fi]
                        if bi >= 0:
                            bip_ents.append((bi, r, c, val))
                            act_set.add(r)
                            act_set.add(c)
                            if val != 0:
                                has_nz = True
                    rem -= take
                if bip_ents and has_nz:
                    act_sorted = sorted(act_set)
                    ka = len(act_sorted)
                    rc_map = [0] * k
                    for new_idx, old_idx in enumerate(act_sorted):
                        rc_map[old_idx] = new_idx
                    mapped = [(bi, rc_map[r], rc_map[c], val) for (bi, r, c, val) in bip_ents]
                    m7_blocks.append((ka, norm, mapped))
            require(f.tell() == fsize, f"{fname}: trailing bytes after last block")

    require(len(m7_blocks) == 9, f"Expected 9 bipartite m=7 blocks, got {len(m7_blocks)}")

    # 3. Validate and group m7_cuts
    m7_by_b = {}
    for entry in m7_cuts_raw:
        bi = entry["bi"]
        W_i = entry["W"]
        V_i = entry["V"]
        require(is_strict_int(bi) and 0 <= bi < 9, f"Invalid m7 block index {bi}")
        require(is_strict_int(W_i) and W_i >= 1, f"Non-positive m7 weight {W_i}")
        require(len(V_i) == m7_blocks[bi][0] and all(is_strict_int(x) for x in V_i),
                f"Invalid m7 vector on block {bi}")
        m7_by_b.setdefault(bi, []).append((W_i, V_i))

    L7 = 1
    for bi in m7_by_b:
        L7 = math.lcm(L7, m7_blocks[bi][1])

    psd7_num = [0] * Nb7
    tot_m7_ents = 0
    for bi, cuts in sorted(m7_by_b.items()):
        ka, norm7, mapped = m7_blocks[bi]
        sm7 = exact_div(L7, norm7)
        Z7, _ = build_psd_matrix_scaled(ka, cuts, sm7)
        for flag_bi, r, c, val in mapped:
            psd7_num[flag_bi] += val * Z7[r][c]
        tot_m7_ents += len(mapped)

    print(f"  Extracted 9/9 bipartite m=7 blocks (Nb7={Nb7}); evaluated {len(m7_cuts_raw)} cuts across "
          f"{len(m7_by_b)} active blocks ({tot_m7_ents:,} bipartite entries, L7={L7}).")
    print(f"[PASS] Stage 3 complete ({fmt_ms(t0)}).")
    return Nb7, L7, psd7_num


def scan_m8_block_headers(m8_dir):
    """Read exact block metadata (path, data_offset, kf, nnz, norm) for all 36 m=8 blocks."""
    s6l7_path = os.path.join(m8_dir, "m8_bip_s6l7.bin")
    s2s4_path = os.path.join(m8_dir, "m8_bip_s2s4.bin")
    blocks_info = []
    for path in (s6l7_path, s2s4_path):
        fsize = os.path.getsize(path)
        with open(path, "rb") as f:
            n8, nt = struct.unpack("<II", f.read(8))
            require(n8 == 357491, f"{path}: N8 mismatch {n8}")
            for _ in range(nt):
                kf, nnz, norm = struct.unpack("<III", f.read(12))
                data_off = f.tell()
                nbytes = nnz * 12
                require(data_off + nbytes <= fsize, f"{path}: block exceeds EOF")
                blocks_info.append((path, data_off, kf, nnz, norm))
                f.seek(nbytes, os.SEEK_CUR)
            require(f.tell() == fsize, f"{path}: trailing bytes after last block")
    require(len(blocks_info) == 36, f"Expected 36 m=8 blocks, got {len(blocks_info)}")
    return blocks_info


def eval_m8_shard_worker(args):
    """Pure-Python arbitrary-precision exact worker evaluating a list of (t, path, off, kf, nnz, sm, cuts)."""
    N8, shard_tasks = args
    acc = [0] * N8
    unpack_iter = struct.Struct("<IHHi").iter_unpack
    chunk_ents = 1000000
    max_abs_unscaled = 0
    total_ents = 0

    for t, path, data_off, kf, nnz, sm, cuts in shard_tasks:
        Z_scaled, blk_max = build_psd_matrix_scaled(kf, cuts, sm)
        if blk_max > max_abs_unscaled:
            max_abs_unscaled = blk_max
        with open(path, "rb") as f:
            f.seek(data_off)
            rem = nnz
            while rem > 0:
                take = chunk_ents if rem > chunk_ents else rem
                buf = f.read(take * 12)
                require(len(buf) == take * 12, f"Short read in m=8 block {t}")
                # Unsigned <IHHi guarantees fi >= 0, r >= 0, c >= 0; explicit r <= c enforces
                # upper-triangular product-table storage; out-of-range fi/r/c raises IndexError immediately
                for fi, r, c, val in unpack_iter(buf):
                    if r > c:
                        raise RuntimeError(f"VERIFICATION FAILED: m8 lower-triangle entry r={r} > c={c} in block {t}")
                    acc[fi] += val * Z_scaled[r][c]
                rem -= take
        total_ents += nnz
    return acc, max_abs_unscaled, total_ents


def evaluate_m8_pure_python(N8, m8_cuts_raw, jobs, m8_dir):
    t0 = time.monotonic_ns()
    print(f"\n=== Stage 4: Pure-Python Exact Arbitrary-Precision m = 8 PSD Evaluation (jobs={jobs}) ===")
    blocks_info = scan_m8_block_headers(m8_dir)

    m8_by_t = {}
    for entry in m8_cuts_raw:
        t = entry["t"]
        W_i = entry["W"]
        V_i = entry["V"]
        require(is_strict_int(t) and 0 <= t < 36, f"Invalid m=8 block index {t}")
        require(is_strict_int(W_i) and W_i >= 1, f"Non-positive m=8 weight {W_i}")
        kf = blocks_info[t][2]
        require(len(V_i) == kf and all(is_strict_int(x) for x in V_i),
                f"Invalid m=8 vector on block {t}")
        m8_by_t.setdefault(t, []).append((W_i, V_i))

    L8 = 1
    for t in m8_by_t:
        L8 = math.lcm(L8, blocks_info[t][4])

    tasks = []
    for t, cuts in sorted(m8_by_t.items()):
        path, data_off, kf, nnz, norm = blocks_info[t]
        sm = exact_div(L8, norm)
        tasks.append((t, path, data_off, kf, nnz, sm, cuts))

    if jobs <= 1:
        acc8, max_abs_Z8, total_ents = eval_m8_shard_worker((N8, tasks))
    else:
        # Longest-processing-time (nnz) greedy bin packing across <= jobs workers
        sorted_tasks = sorted(tasks, key=lambda x: x[4], reverse=True)
        shards = [[] for _ in range(jobs)]
        loads = [0] * jobs
        for tk in sorted_tasks:
            best_w = 0
            for w in range(1, jobs):
                if loads[w] < loads[best_w]:
                    best_w = w
            shards[best_w].append(tk)
            loads[best_w] += tk[4]
        with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as ex:
            results = list(ex.map(eval_m8_shard_worker, [(N8, s) for s in shards]))
        acc8 = results[0][0]
        max_abs_Z8 = results[0][1]
        total_ents = results[0][2]
        for r_acc, r_max, r_ents in results[1:]:
            for fi in range(N8):
                acc8[fi] += r_acc[fi]
            if r_max > max_abs_Z8:
                max_abs_Z8 = r_max
            total_ents += r_ents

    print(f"  Evaluated {len(m8_cuts_raw)} exact integer rank-1 PSD cuts across {len(m8_by_t)} active m=8 blocks "
          f"({total_ents:,} entries, L8={L8}, max|Z8|={max_abs_Z8:,}).")
    print(f"[PASS] Stage 4 complete ({fmt_ms(t0)}).")
    return L8, acc8


def verify_certificate_pure_python(cert_path, jobs=1, tables_dir=None, m7_tables_dir=None, m8_tables_dir=None):
    t_all = time.monotonic_ns()
    is_default_v2 = (os.path.abspath(cert_path) == os.path.abspath(DEFAULT_CERT))
    m7_dir, m8_dir = resolve_table_dirs(tables_dir, m7_tables_dir=m7_tables_dir, m8_tables_dir=m8_tables_dir)

    # Stage 1: SHA-256 digests
    verify_all_sha256(cert_path, m7_dir, m8_dir, check_cert_pin=is_default_v2)

    # Parse and strictly validate JSON certificate
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)
    require(cert.get("format") == "harborth_bip_m8_exact_rank1_v1", "Unexpected certificate format")
    c_num = cert["c_slope_num"]
    c_den = cert["c_slope_den"]
    require(is_strict_int(c_num) and is_strict_int(c_den) and c_den > 0, "Invalid c_slope")
    c_frac = Fraction(c_num, c_den)

    SW = cert["scales"]["SW"]
    SV = cert["scales"]["SV"]
    SY = cert["scales"]["SY"]
    require(is_strict_int(SW) and SW > 0 and is_strict_int(SV) and SV > 0 and is_strict_int(SY) and SY > 0,
            "Invalid scales")
    DEN_PSD = SW * SV * SV

    Y_int = cert["Y_int"]
    require(len(Y_int) == 5 and all(is_strict_int(y) for y in Y_int), "Invalid Y_int")

    # Stage 2: Full metadata & raw flags_bip_m8.bin check
    N8, p_counts, part_ids, c22s, vdiffs, sub7s = load_and_verify_metadata(m8_dir)

    # Stage 3: Pure-Python exact m=7 evaluation
    Nb7, L7, psd7_num = evaluate_m7_pure_python(cert["m7_cuts"], m7_dir)

    # Stage 4: Pure-Python exact m=8 evaluation across ALL 357,491 flags
    L8, acc8 = evaluate_m8_pure_python(N8, cert["m8_cuts"], jobs, m8_dir)

    # Stage 5: Exact common-denominator minimum slack across ALL 357,491 flags
    t5 = time.monotonic_ns()
    print("\n=== Stage 5: Exact Common-Denominator Min-Slack Across All 357,491 Flags ===")
    D_OBJ = math.lcm(105, 35 * c_frac.denominator)
    D_TOT = math.lcm(D_OBJ, SY, L8 * DEN_PSD, 8 * L7 * DEN_PSD)
    mul_c22 = exact_div(D_TOT, 105) * 16
    mul_v = exact_div(D_TOT, 35 * c_frac.denominator) * c_frac.numerator
    mul_y = exact_div(D_TOT, SY)
    mul_8 = exact_div(D_TOT, L8 * DEN_PSD)
    mul_7 = exact_div(D_TOT, 8 * L7 * DEN_PSD)

    min_slack_p = [None, None, None, None, None]
    argmin_p = [-1, -1, -1, -1, -1]
    for fi in range(N8):
        p = part_ids[fi]
        u0, u1, u2, u3, u4, u5, u6, u7 = sub7s[fi]
        acc7 = (
            psd7_num[u0] + psd7_num[u1] + psd7_num[u2] + psd7_num[u3]
            + psd7_num[u4] + psd7_num[u5] + psd7_num[u6] + psd7_num[u7]
        )
        sl = (
            mul_c22 * c22s[fi]
            - mul_v * vdiffs[fi]
            - mul_y * Y_int[p]
            - mul_8 * acc8[fi]
            - mul_7 * acc7
        )
        cur = min_slack_p[p]
        if cur is None or sl < cur:
            min_slack_p[p] = sl
            argmin_p[p] = fi

    probs8 = (
        Fraction(2, 256),
        Fraction(16, 256),
        Fraction(56, 256),
        Fraction(112, 256),
        Fraction(70, 256),
    )
    require(sum(probs8) == 1, "Partition probabilities do not sum to 1")

    lb_unclipped = Fraction(0)
    lb_clipped = Fraction(0)
    for p in range(5):
        sf = Fraction(min_slack_p[p], D_TOT)
        base_y = Fraction(Y_int[p], SY)
        lb_unclipped += probs8[p] * (base_y + sf)
        lb_clipped += probs8[p] * (base_y + (sf if sf < 0 else Fraction(0)))
        print(f"  part {p} (prob={str(probs8[p]):>6s}, n={p_counts[p]:6d}, argmin={argmin_p[p]:6d}): "
              f"min_slack = {fmt_dec(sf.numerator, sf.denominator, 12)}")

    require(lb_clipped <= 1, "Sanity failure: gamma_8 > 1 exceeds Zarankiewicz drawing")

    print("\n================ 100% PURE-PYTHON EXACT RATIONAL m = 8 BIPARTITE THEOREM ================")
    print(f"  slope c                    = {c_frac}")
    print(f"  EXACT gamma_8 (clipped)    = {lb_clipped.numerator} / {lb_clipped.denominator}")
    print(f"  Truncated 12-digit decimal = {fmt_dec(lb_clipped.numerator, lb_clipped.denominator, 12)}")
    print(f"  EXACT gamma_8 (unclipped)  = {fmt_dec(lb_unclipped.numerator, lb_unclipped.denominator, 12)}")

    if is_default_v2:
        require(
            lb_clipped.numerator == EXPECTED_NUM and lb_clipped.denominator == EXPECTED_DEN,
            f"Exact rational mismatch: got {lb_clipped.numerator}/{lb_clipped.denominator}, "
            f"expected {EXPECTED_NUM}/{EXPECTED_DEN}",
        )
        print("  [PASS] Bit-for-bit exact rational match with 110372242306411920313 / 115200000000000000000!")

    print(f"[PASS] Stage 5 complete ({fmt_ms(t5)}).")
    print(f"\nALL 5 STAGES PASSED 100% in {fmt_ms(t_all)} "
          f"(PURE PYTHON STDLIB ONLY, NO CUSTOM C EVALUATOR, ZERO NUMPY, ZERO CTYPES, ZERO FLOATS, ZERO ASSERTS, ZERO '/').")


def main():
    ap = argparse.ArgumentParser(description="100% Pure-Python exact verifier for bip_m8_pure_v2_cert.json.gz")
    ap.add_argument("--cert", type=str, default=DEFAULT_CERT)
    ap.add_argument("--jobs", type=int, default=1, help="Worker processes (1 or 2)")
    ap.add_argument(
        "--tables-dir",
        type=str,
        default=None,
        help="Directory containing upstream m=7/m=8 binary tables (default: auto-detect '.', '..', or '../..')",
    )
    ap.add_argument("--m7-tables-dir", type=str, default=None, help="Optional separate directory for m=7 binary tables")
    ap.add_argument("--m8-tables-dir", type=str, default=None, help="Optional separate directory for m=8 binary tables")
    args = ap.parse_args()
    require(args.jobs in (1, 2), f"--jobs must be 1 or 2, got {args.jobs}")
    verify_certificate_pure_python(
        args.cert,
        jobs=args.jobs,
        tables_dir=args.tables_dir,
        m7_tables_dir=args.m7_tables_dir,
        m8_tables_dir=args.m8_tables_dir,
    )


if __name__ == "__main__":
    main()
