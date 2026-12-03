#!/usr/bin/env python3
"""
Standalone exact-rational verifier for the m = 8 2-color bipartite flag-algebra
certificates (bip_m8_pure_cert.json.gz, bip_m8_c08_cert.json.gz, bip_m8_c12_cert.json.gz)
and exact merged-side K_{n,2n} subsampling composition with certificates/merged7.json.

All bound arithmetic uses exact arbitrary-precision integers and fractions.Fraction
(with overflow-checked 128-bit integer C acceleration in exact_bip_m8_eval.c and
independent pure-Python arbitrary-precision cross-checks on 257 flags including all
5 partition argmins). Zero assert statements; fail-closed under `python3 -B -O -W error`.
"""
import argparse
import ctypes
import gzip
import json
import math
import os
import struct
import sys
import time
from fractions import Fraction
import numpy as np

VER_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_DIR = os.path.dirname(VER_DIR)
DEFAULT_CERT_DIR = os.path.join(REPO_DIR, "certificates")


def require(cond, msg="Verification failed"):
    if not cond:
        raise ValueError(msg)


def is_strict_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def load_m7_exact_blocks(m7_dir):
    dt = np.dtype([
        ("V", np.int32), ("cols", np.uint8, (7,)), ("deg", np.uint8, (7,)),
        ("rots", np.uint8, (7, 7)), ("pad", np.uint8, (5,)), ("chi4", np.uint64),
    ])
    flags7 = np.fromfile(os.path.join(m7_dir, "flags_m7.bin"), dtype=dt)
    N7 = len(flags7)
    require(N7 == 164909, f"Unexpected N7={N7}")
    cnts = np.column_stack([np.sum(flags7["cols"] == c, axis=1) for c in range(3)])
    parts_s = np.sort(cnts, axis=1)[:, ::-1]
    bip_idx = np.where(parts_s[:, 2] == 0)[0]
    Nb = len(bip_idx)
    require(Nb == 888, f"Unexpected 2-color m=7 count Nb={Nb}")
    g2b = np.full(N7, -1, dtype=np.int32)
    g2b[bip_idx] = np.arange(Nb, dtype=np.int32)

    blocks = []
    for fname, is_t3 in [("m7_tier2_blocks.bin", False), ("m7_tier3_blocks.bin", True)]:
        path = os.path.join(m7_dir, fname)
        with open(path, "rb") as f:
            n7, nb = struct.unpack("<II", f.read(8))
            require(n7 == N7, f"m7 flag count mismatch in {fname}: {n7} != {N7}")
            entry_dt = np.dtype([("fi", "<i4"), ("r", "<i2"), ("c", "<i2"), ("val", "<i4")])
            for _ in range(nb):
                k, nnz, norm = struct.unpack("<III", f.read(12))
                f.seek((32 + k * 48) if is_t3 else (k * 32), os.SEEK_CUR)
                ents = np.fromfile(f, dtype=entry_dt, count=nnz)
                require(len(ents) == nnz, f"Truncated read in {fname}")
                bi_arr = g2b[ents["fi"]]
                mask = (bi_arr >= 0)
                if not np.any(mask):
                    continue
                sub = ents[mask]
                bi_s = bi_arr[mask]
                act = np.unique(np.concatenate([sub["r"], sub["c"]]))
                ka = len(act)
                r_map = np.searchsorted(act, sub["r"])
                c_map = np.searchsorted(act, sub["c"])
                if np.any(sub["val"] != 0):
                    blocks.append((
                        int(ka), int(norm),
                        bi_s.astype(np.int32),
                        r_map.astype(np.int32),
                        c_map.astype(np.int32),
                        sub["val"].astype(np.int64),
                    ))
    require(len(blocks) == 9, f"Expected 9 restricted m=7 blocks, got {len(blocks)}")
    return Nb, blocks


def spot_check_metadata_against_raw_flags(flags_path, meta, n_samples=5000):
    """Independently decode raw BipFlag structs (144 B each) and verify part_id, c22, s32, and d32."""
    rec_sz = 144
    N8 = len(meta)
    require(os.path.getsize(flags_path) == N8 * rec_sz, "flags_bip_m8.bin size mismatch!")
    part_map = {(8, 0): 0, (7, 1): 1, (6, 2): 2, (5, 3): 3, (4, 4): 4}
    step = max(1, N8 // n_samples)
    indices = sorted(set([0, 1, 2, N8 - 1] + list(range(0, N8, step))))
    with open(flags_path, "rb") as f:
        for fi in indices:
            f.seek(fi * rec_sz)
            buf = f.read(rec_sz)
            require(len(buf) == rec_sz, f"Truncated flag record at fi={fi}")
            n0, n1 = buf[0], buf[1]
            chi4 = struct.unpack_from("<Q", buf, 136)[0]
            require((n0, n1) in part_map, f"Unexpected partition ({n0},{n1}) at fi={fi}")
            require(int(meta["part_id"][fi]) == part_map[(n0, n1)], f"part_id mismatch at fi={fi}")
            require(int(meta["c22"][fi]) == chi4.bit_count(), f"c22 mismatch at fi={fi}")
            s32_c, d32_c = 0, 0
            if n0 >= 3 and n1 >= 2:
                pos1 = [[0] * n0 for _ in range(n1)]
                for j in range(n1):
                    off = 2 + 64 + j * 8
                    for k in range(n0):
                        pos1[j][buf[off + k]] = k
                for a in range(n0):
                    for b in range(a + 1, n0):
                        for c in range(b + 1, n0):
                            ch = [((pos1[j][a] < pos1[j][b]) + (pos1[j][b] < pos1[j][c]) + (pos1[j][c] < pos1[j][a])) == 2 for j in range(n1)]
                            for u in range(n1):
                                for v in range(u + 1, n1):
                                    if ch[u] == ch[v]:
                                        s32_c += 1
                                    else:
                                        d32_c += 1
            if n1 >= 3 and n0 >= 2:
                pos0 = [[0] * n1 for _ in range(n0)]
                for i in range(n0):
                    off = 2 + i * 8
                    for k in range(n1):
                        pos0[i][buf[off + k]] = k
                for a in range(n1):
                    for b in range(a + 1, n1):
                        for c in range(b + 1, n1):
                            ch = [((pos0[i][a] < pos0[i][b]) + (pos0[i][b] < pos0[i][c]) + (pos0[i][c] < pos0[i][a])) == 2 for i in range(n0)]
                            for u in range(n0):
                                for v in range(u + 1, n0):
                                    if ch[u] == ch[v]:
                                        s32_c += 1
                                    else:
                                        d32_c += 1
            require(int(meta["s32"][fi]) == s32_c and int(meta["d32"][fi]) == d32_c,
                    f"s32/d32 mismatch at fi={fi}")
    return len(indices)


def pure_python_crosscheck_m8(block_paths, active_Z_py, L8, norm8, N8, test_fis, c_hi, c_lo):
    """Independently accumulate exact Python arbitrary-precision ints over raw block binaries."""
    lut = np.zeros(N8, dtype=np.bool_)
    lut[test_fis] = True
    py_acc = {fi: 0 for fi in test_fis}
    entry_dt = np.dtype([("fi", "<i4"), ("r", "<i2"), ("c", "<i2"), ("val", "<i4")])
    t_global = 0
    for path in block_paths:
        with open(path, "rb") as f:
            n8, nt = struct.unpack("<II", f.read(8))
            require(n8 == N8, f"Header N8 mismatch in {path}")
            for _ in range(nt):
                kf, nnz, norm = struct.unpack("<III", f.read(12))
                nbytes = nnz * 12
                if t_global not in active_Z_py:
                    f.seek(nbytes, os.SEEK_CUR)
                    t_global += 1
                    continue
                Z = active_Z_py[t_global]
                sm = L8 // norm
                require(norm == norm8[t_global], "Block norm mismatch")
                rem = nnz
                while rem > 0:
                    take = min(rem, 4_000_000)
                    arr = np.fromfile(f, dtype=entry_dt, count=take)
                    require(len(arr) == take, f"Truncated block read in {path}")
                    sub = arr[lut[arr["fi"]]]
                    if len(sub) > 0:
                        for fi, r, c, val in zip(sub["fi"].tolist(), sub["r"].tolist(), sub["c"].tolist(), sub["val"].tolist()):
                            py_acc[fi] += sm * val * Z[r][c]
                    rem -= take
                t_global += 1
    for fi in test_fis:
        c_val = (int(c_hi[fi]) << 64) | int(c_lo[fi])
        require(py_acc[fi] == c_val, f"C vs pure-Python mismatch at fi={fi}: {c_val} != {py_acc[fi]}")
    return len(test_fis)


def main():
    ap = argparse.ArgumentParser(description="Verify exact rational m=8 2-color bipartite certificates.")
    ap.add_argument("--m7-tables-dir", required=True, help="Directory with flags_m7.bin, m7_tier1.bin, m7_tier2_blocks.bin, m7_tier3_blocks.bin")
    ap.add_argument("--m8-tables-dir", required=True, help="Directory with flags_bip_m8.bin, m8_bip_meta.bin, m8_bip_s6l7.bin, m8_bip_s2s4.bin")
    ap.add_argument("--lib", required=True, help="Path to compiled exact_bip_m8_eval.so")
    ap.add_argument("--certs-dir", default=DEFAULT_CERT_DIR, help="Directory containing certificates and expected.json")
    ap.add_argument("certs", nargs="*", default=["bip_m8_pure_cert.json.gz", "bip_m8_c08_cert.json.gz", "bip_m8_c12_cert.json.gz"])
    args = ap.parse_args()

    t0 = time.time()
    flags_path = os.path.join(args.m8_tables_dir, "flags_bip_m8.bin")
    meta_path = os.path.join(args.m8_tables_dir, "m8_bip_meta.bin")
    s6l7_path = os.path.join(args.m8_tables_dir, "m8_bip_s6l7.bin")
    s2s4_path = os.path.join(args.m8_tables_dir, "m8_bip_s2s4.bin")

    meta_dt = np.dtype([
        ("part_id", "<i4"), ("c22", "<i4"), ("s32", "<i4"), ("d32", "<i4"), ("sub7", "<i2", (8,)),
    ])
    with open(meta_path, "rb") as f:
        N8 = struct.unpack("<I", f.read(4))[0]
        meta = np.fromfile(f, dtype=meta_dt, count=N8)
    require(N8 == 357491 and len(meta) == N8, f"Unexpected N8={N8}")
    n_spot = spot_check_metadata_against_raw_flags(flags_path, meta, n_samples=5000)
    part_id = meta["part_id"]
    p_counts = [int(np.sum(part_id == p)) for p in range(5)]
    require(p_counts == [1, 1, 211, 62266, 295012], f"Unexpected partition counts: {p_counts}")
    print(f"[PASS] Metadata spot-check: {n_spot}/{n_spot} raw BipFlag records match part_id/c22/s32/d32 (N8={N8}).", flush=True)

    lib = ctypes.CDLL(args.lib)
    lib.reset_blocks_exact.argtypes = []
    lib.reset_blocks_exact.restype = None
    lib.load_blocks_exact.argtypes = [ctypes.c_char_p]
    lib.load_blocks_exact.restype = ctypes.c_int
    lib.eval_block_i128.argtypes = [
        ctypes.c_int, ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.eval_block_i128.restype = ctypes.c_int

    lib.reset_blocks_exact()
    require(lib.load_blocks_exact(s6l7_path.encode()) == 0, "Failed to load m8_bip_s6l7.bin")
    require(lib.load_blocks_exact(s2s4_path.encode()) == 0, "Failed to load m8_bip_s2s4.bin")

    c_N8, c_nt = ctypes.c_uint32(), ctypes.c_uint32()
    c_kf = (ctypes.c_uint32 * 64)()
    c_nnz = (ctypes.c_uint32 * 64)()
    c_norm = (ctypes.c_uint32 * 64)()
    lib.get_meta_exact(ctypes.byref(c_N8), ctypes.byref(c_nt), c_kf, c_nnz, c_norm)
    require(int(c_N8.value) == N8 and int(c_nt.value) == 36, "Unexpected m=8 block metadata")
    nt8 = int(c_nt.value)
    kf8 = [int(c_kf[t]) for t in range(nt8)]
    norm8 = [int(c_norm[t]) for t in range(nt8)]

    Nb7, m7_blocks = load_m7_exact_blocks(args.m7_tables_dir)

    exp_path = os.path.join(args.certs_dir, "expected.json")
    if os.path.exists(exp_path):
        with open(exp_path, "r", encoding="utf-8") as ef:
            expected = json.load(ef)
    else:
        expected = {}
    m8_expected = expected.get("m8_bipartite_certificates", {})

    pid_list = part_id.tolist()
    c22_list = meta["c22"].tolist()
    vdiff_list = (meta["s32"] - meta["d32"]).tolist()
    sub7_list = meta["sub7"].tolist()
    probs8 = [Fraction(2, 256), Fraction(16, 256), Fraction(56, 256), Fraction(112, 256), Fraction(70, 256)]

    for cname in args.certs:
        cpath = cname if os.path.isabs(cname) else os.path.join(args.certs_dir, cname)
        bname = os.path.basename(cpath)
        t_c = time.time()
        with gzip.open(cpath, "rt", encoding="utf-8") as f:
            cert = json.load(f)
        require(cert.get("format") == "harborth_bip_m8_exact_rank1_v1", f"Bad format in {bname}")
        c_num, c_den = cert["c_slope_num"], cert["c_slope_den"]
        require(is_strict_int(c_num) and is_strict_int(c_den) and c_den > 0, "Invalid slope")
        c_frac = Fraction(c_num, c_den)
        SW, SV, SY = cert["scales"]["SW"], cert["scales"]["SV"], cert["scales"]["SY"]
        require(all(is_strict_int(x) and x > 0 for x in (SW, SV, SY)), "Invalid scales")
        DEN_PSD = SW * SV * SV
        Y_int = cert["Y_int"]
        require(len(Y_int) == 5 and all(is_strict_int(y) for y in Y_int), "Invalid Y_int")

        m8_by_t = {}
        for entry in cert["m8_cuts"]:
            t, W_i, V_i = entry["t"], entry["W"], entry["V"]
            require(is_strict_int(t) and 0 <= t < nt8, "Bad m8 block index")
            require(is_strict_int(W_i) and W_i >= 1, "Non-positive m8 weight")
            require(len(V_i) == kf8[t] and all(is_strict_int(x) for x in V_i), "Bad m8 vector")
            m8_by_t.setdefault(t, []).append((W_i, V_i))

        m7_by_b = {}
        for entry in cert["m7_cuts"]:
            bi, W_i, V_i = entry["bi"], entry["W"], entry["V"]
            require(is_strict_int(bi) and 0 <= bi < len(m7_blocks), "Bad m7 block index")
            require(is_strict_int(W_i) and W_i >= 1, "Non-positive m7 weight")
            require(len(V_i) == m7_blocks[bi][0] and all(is_strict_int(x) for x in V_i), "Bad m7 vector")
            m7_by_b.setdefault(bi, []).append((W_i, V_i))

        L8 = 1
        for t in m8_by_t:
            L8 = math.lcm(L8, norm8[t])
        L7 = 1
        for bi in m7_by_b:
            L7 = math.lcm(L7, m7_blocks[bi][1])

        out_hi = np.zeros(N8, dtype=np.int64)
        out_lo = np.zeros(N8, dtype=np.uint64)
        active_Z_py = {}
        for t, cuts in sorted(m8_by_t.items()):
            kf = kf8[t]
            Z_py = [[0] * kf for _ in range(kf)]
            for W_i, V_i in cuts:
                for r in range(kf):
                    wr = W_i * V_i[r]
                    if wr == 0:
                        continue
                    Zr = Z_py[r]
                    for c in range(r, kf):
                        Zr[c] += wr * V_i[c]
            for r in range(kf):
                for c in range(r + 1, kf):
                    Z_py[c][r] = Z_py[r][c]
            blk_max = max(abs(Z_py[r][c]) for r in range(kf) for c in range(kf))
            require(blk_max < (1 << 62), f"int64 headroom exceeded at block {t}")
            active_Z_py[t] = Z_py
            Z_np = np.ascontiguousarray(Z_py, dtype=np.int64)
            rc = lib.eval_block_i128(
                t, L8 // norm8[t],
                Z_np.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                out_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                out_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            )
            require(rc == 0, f"C __int128 evaluator failed at block {t}: rc={rc}")

        psd7_num = [0] * Nb7
        for bi, cuts in sorted(m7_by_b.items()):
            ka, norm7, bi_s, r_map, c_map, vals = m7_blocks[bi]
            Z7 = [[0] * ka for _ in range(ka)]
            for W_i, V_i in cuts:
                for r in range(ka):
                    wr = W_i * V_i[r]
                    if wr == 0:
                        continue
                    Zr = Z7[r]
                    for c in range(r, ka):
                        Zr[c] += wr * V_i[c]
            for r in range(ka):
                for c in range(r + 1, ka):
                    Z7[c][r] = Z7[r][c]
            sm7 = L7 // norm7
            for idx in range(len(bi_s)):
                psd7_num[int(bi_s[idx])] += sm7 * int(vals[idx]) * Z7[int(r_map[idx])][int(c_map[idx])]

        D_OBJ = math.lcm(105, 35 * c_frac.denominator)
        D_TOT = math.lcm(D_OBJ, SY, L8 * DEN_PSD, 8 * L7 * DEN_PSD)
        mul_c22 = (D_TOT // 105) * 16
        mul_v = (D_TOT // (35 * c_frac.denominator)) * c_frac.numerator
        mul_y = D_TOT // SY
        mul_8 = D_TOT // (L8 * DEN_PSD)
        mul_7 = D_TOT // (8 * L7 * DEN_PSD)

        hi_list = out_hi.tolist()
        lo_list = out_lo.tolist()
        min_slack_p = [None] * 5
        argmin_p = [-1] * 5
        for fi in range(N8):
            p = pid_list[fi]
            acc8 = (hi_list[fi] << 64) | lo_list[fi]
            s7 = sub7_list[fi]
            acc7 = (psd7_num[s7[0]] + psd7_num[s7[1]] + psd7_num[s7[2]] + psd7_num[s7[3]]
                    + psd7_num[s7[4]] + psd7_num[s7[5]] + psd7_num[s7[6]] + psd7_num[s7[7]])
            sl = (mul_c22 * c22_list[fi] - mul_v * vdiff_list[fi]
                  - mul_y * Y_int[p] - mul_8 * acc8 - mul_7 * acc7)
            cur = min_slack_p[p]
            if cur is None or sl < cur:
                min_slack_p[p] = sl
                argmin_p[p] = fi

        test_fis = sorted(set(argmin_p + [0, 1, 2, N8 - 1] + list(range(0, N8, N8 // 250))))
        n_cc = pure_python_crosscheck_m8([s6l7_path, s2s4_path], active_Z_py, L8, norm8, N8, test_fis, out_hi, out_lo)

        lb_clipped = sum(probs8[p] * Fraction(Y_int[p], SY) + probs8[p] * min(Fraction(0), Fraction(min_slack_p[p], D_TOT)) for p in range(5))
        require(lb_clipped <= 1, "Sanity violation: gamma_8 > 1")
        g_str = f"{lb_clipped.numerator}/{lb_clipped.denominator}"
        print(f"[PASS] {bname} (slope={c_frac}, {n_cc}/{n_cc} pure-Py bit-exact): gamma_8 = {g_str} ({float(lb_clipped):.10f}) [{time.time()-t_c:.2f}s]", flush=True)

        if bname in m8_expected:
            require(g_str == m8_expected[bname]["gamma8_clipped_exact"], f"Mismatch vs expected.json on {bname}: {g_str}")

        if c_frac == 0:
            # Independently re-verify certificates/merged7.json via verifiers/verify7.py
            sys.path.insert(0, VER_DIR)
            import verify7 as v7
            atlas6_path = os.path.join(args.certs_dir, "atlas6.json")
            m6_blocks_v7 = v7.build_exact_m6_s4_l5_counts(atlas6_path)
            m7_res = v7.verify_certificate(
                os.path.join(args.certs_dir, "merged7.json"),
                atlas6_path, args.m7_tables_dir, m6_blocks=m6_blocks_v7, pure_python=False
            )
            require(list(m7_res["active_zar"].keys()) == ["1"], f"Unexpected active_zar: {m7_res['active_zar']}")
            mz1 = Fraction(m7_res["active_zar"]["1"])
            b7 = Fraction(m7_res["lb_clipped_exact"])
            comp = b7 - mz1 * Fraction(560, 3) * (1 - lb_clipped)
            comp_str = f"{comp.numerator}/{comp.denominator}"
            print(f"[PASS] Pure m=7+m=8 K_{{n,n,n}} composition = {comp_str} ({float(comp):.10f})", flush=True)
            if bname in m8_expected and "knnn_pure_composition_exact" in m8_expected[bname]:
                require(comp_str == m8_expected[bname]["knnn_pure_composition_exact"], f"Composition mismatch: {comp_str}")

        if c_frac == Fraction(6, 5):
            at_5pct = lb_clipped + Fraction(6, 5) * Fraction(1, 20)
            require(at_5pct > 1, "Failed Zarankiewicz threshold above 1/20")
            at5_str = f"{at_5pct.numerator}/{at_5pct.denominator}"
            print(f"[PASS] Asymptotic Zarankiewicz at V_avg >= 1/20: {at5_str} ({float(at_5pct):.10f} > 1)", flush=True)
            if bname in m8_expected and "zar_at_5pct_exact" in m8_expected[bname]:
                require(at5_str == m8_expected[bname]["zar_at_5pct_exact"], f"5% threshold mismatch: {at5_str}")

    print(f"ALL m=8 EXACT RATIONAL CERTIFICATES VERIFIED in {time.time()-t0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
