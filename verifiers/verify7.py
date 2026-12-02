"""Standalone, pickle-free, zero-floating-point exact arbitrary-precision verifier for
Phase 2 m=7 flag-algebra certificates (pure7.json and merged7.json).

Features:
  - ZERO pickle files loaded; ZERO floating-point arithmetic in verification!
  - Reconstructs all 6 lifted m=6 (s=4, l=5) integer count tables directly from atlas6.json
    in pure Python int (denominator 8640, zero binary64 rounding).
  - Supports UB-free C __int128 fast path (exact_m7_eval.so) AND pure-Python arbitrary-precision
    int streaming (--pure-python) for Tier-2 and Tier-3 tables.
  - Reports exact partition minima, both clipped (min(0, m[t])) and unclipped (m[t]) exact
    rational lower bounds, and (when G1: K_{n,2n} is active) the exact Balogh et al. (0.96936)
    corollary without assuming the Zarankiewicz conjecture.
"""
import os
import sys
import json
import math
import time
import struct
import ctypes
import argparse
import itertools
from fractions import Fraction

from products6 import build_exact_m6_s4_l5_counts

PARTS_7 = [(7,0,0), (6,1,0), (5,2,0), (5,1,1), (4,3,0), (4,2,1), (3,3,1), (3,2,2)]
N_ZAR = 22
D_COMMON = 60480
T2_MULTS = [216, 24, 144, 48]  # 60480 / [280, 2520, 420, 1260]


def _req(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def load_tier1_bin(path):
    """Load m7_tier1_data.bin directly with Python struct (zero numpy dependency!)."""
    with open(path, "rb") as f:
        n7, nzar = struct.unpack("<2I", f.read(8))
        _req(n7 == 164909 and nzar == N_ZAR, f"Unexpected N7={n7}, nzar={nzar}")
        raw = f.read()
    rec = struct.Struct("<3i7h2x22i")
    _req(rec.size == 116 and len(raw) == n7 * 116, f"Unexpected tier1 record size/length")
    part_id = [0] * n7
    c22 = [0] * n7
    c211 = [0] * n7
    sub6 = [None] * n7
    zar_all = [None] * n7
    for i in range(n7):
        u = rec.unpack_from(raw, i * 116)
        part_id[i] = u[0]
        c22[i] = u[1]
        c211[i] = u[2]
        sub6[i] = u[3:10]
        zar_all[i] = u[10:32]
    return n7, part_id, c22, c211, sub6, zar_all


def gram_from_R_int(R_rows):
    """Exact Gram matrix Z = R^T R in arbitrary-precision Python int."""
    if not R_rows:
        return []
    r = len(R_rows)
    k = len(R_rows[0])
    Z = [[0] * k for _ in range(k)]
    for i in range(k):
        for j in range(i, k):
            s = 0
            for t in range(r):
                s += R_rows[t][i] * R_rows[t][j]
            Z[i][j] = s
            Z[j][i] = s
    return Z


def accum_t2_pure_python(bin_path, R_t2_int, acc):
    """Pure-Python arbitrary-precision exact accumulation over m7_tier2_blocks.bin."""
    with open(bin_path, "rb") as f:
        n7, nb = struct.unpack("<II", f.read(8))
        _req(n7 == len(acc) and nb == 4, f"Unexpected Tier-2 header: n7={n7}, nb={nb}")
        entry_st = struct.Struct("<ihhi")  # int32 fi, int16 r, int16 c, int32 val (12 bytes)
        for b in range(4):
            k, nnz, norm = struct.unpack("<III", f.read(12))
            _req(60480 % norm == 0 and 60480 // norm == T2_MULTS[b], f"Unexpected Tier-2 norm {norm} on block {b}")
            f.seek(k * 32, os.SEEK_CUR)  # skip SFKey[k]
            R = R_t2_int[b]
            mult = T2_MULTS[b]
            nbytes = nnz * 12
            if not R:
                f.seek(nbytes, os.SEEK_CUR)
                continue
            _req(len(R[0]) == k, f"Tier-2 R width mismatch on block {b}")
            Z = gram_from_R_int(R)
            rem = nnz
            while rem > 0:
                take = min(rem, 65536)
                buf = f.read(take * 12)
                for fi, r, c, val in entry_st.iter_unpack(buf):
                    acc[fi] += mult * val * Z[r][c]
                rem -= take


def accum_t3_pure_python(bin_path, t3_exact, acc):
    """Pure-Python arbitrary-precision exact accumulation over m7_tier3_blocks.bin."""
    with open(bin_path, "rb") as f:
        n7, nt = struct.unpack("<II", f.read(8))
        _req(n7 == len(acc), f"Unexpected Tier-3 header n7={n7}")
        entry_st = struct.Struct("<ihhi")
        for t in range(nt):
            nf, nnz, norm = struct.unpack("<III", f.read(12))
            _req(norm == 30240, f"Unexpected Tier-3 norm {norm} on type {t}")
            f.seek(32 + nf * 48, os.SEEK_CUR)  # skip type key (32B) + flag keys (nf * 48B)
            key = str(t)
            nbytes = nnz * 12
            if key not in t3_exact:
                f.seek(nbytes, os.SEEK_CUR)
                continue
            weights = t3_exact[key]["weights"]
            vecs = t3_exact[key]["vectors"]
            _req(all(w >= 0 for w in weights), f"Negative Tier-3 weight on type {t}!")
            Z = [[0] * nf for _ in range(nf)]
            for w, v in zip(weights, vecs):
                _req(len(v) == nf, f"Tier-3 vector length mismatch on type {t}")
                if w == 0:
                    continue
                for i in range(nf):
                    wi = w * v[i]
                    if wi == 0:
                        continue
                    Zi = Z[i]
                    for j in range(i, nf):
                        Zi[j] += wi * v[j]
            for i in range(nf):
                for j in range(i + 1, nf):
                    Z[j][i] = Z[i][j]
            rem = nnz
            while rem > 0:
                take = min(rem, 65536)
                buf = f.read(take * 12)
                for fi, r, c, val in entry_st.iter_unpack(buf):
                    acc[fi] += 2 * val * Z[r][c]
                rem -= take


def accum_t23_c_fast(lib_path, t2_bin, t3_bin, cert, n7):
    """Fast C __int128 exact accumulation (requires numpy + exact_m7_eval.so)."""
    import numpy as np
    lib = ctypes.CDLL(lib_path)
    lib.accum_t2_from_R_i128.argtypes = [
        ctypes.c_char_p, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64), ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_uint64)
    ]
    lib.accum_t3_from_rank1_i128.argtypes = [
        ctypes.c_char_p, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_int64),
        ctypes.c_int64, ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_uint64)
    ]
    acc_hi = np.zeros(n7, dtype=np.int64)
    acc_lo = np.zeros(n7, dtype=np.uint64)
    t2_b = t2_bin.encode("utf-8")
    t3_b = t3_bin.encode("utf-8")
    for b in range(4):
        R_list = cert["R_t2_int"][b]
        if not R_list:
            continue
        R = np.ascontiguousarray(R_list, dtype=np.int64)
        rc = lib.accum_t2_from_R_i128(
            t2_b, b, R.shape[0], R.shape[1],
            R.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            T2_MULTS[b],
            acc_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            acc_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))
        )
        require(rc == 0, f"accum_t2 failed rc={rc}")
    for t_str, entry in cert["t3_exact"].items():
        W = np.ascontiguousarray(entry["weights"], dtype=np.int64)
        V = np.ascontiguousarray(entry["vectors"], dtype=np.int64)
        require(bool(np.all(W >= 0)), f"Negative weight in t3 type {t_str}")
        rc = lib.accum_t3_from_rank1_i128(
            t3_b, int(t_str), len(W), V.shape[1],
            W.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            V.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            2,
            acc_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            acc_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))
        )
        require(rc == 0, f"accum_t3 failed rc={rc}")
    return [(int(acc_hi[i]) << 64) + int(acc_lo[i]) for i in range(n7)]


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def verify_certificate(cert_path, atlas6_path, tables_dir, m6_blocks=None, pure_python=False):
    t0 = time.time()
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    mode = cert["mode"]
    S2 = int(cert["scales"]["S2"])
    require(int(cert["scales"]["D_common"]) == D_COMMON, "D_common mismatch")
    D_TOT = D_COMMON * S2

    Y_int = [int(x) for x in cert["Y_int"]]
    MZ_int = [int(x) for x in cert["MZ_int"]]
    require(len(Y_int) == 8 and len(MZ_int) == N_ZAR and all(m >= 0 for m in MZ_int), "Invalid Y_int or MZ_int")
    if mode == "PURE":
        require(all(m == 0 for m in MZ_int), "PURE mode must have zero Zarankiewicz multipliers!")

    if m6_blocks is None:
        m6_blocks = build_exact_m6_s4_l5_counts(atlas6_path)

    # 1. Exact lifted m=6 s4_l5 contribution in pure Python int (ZERO floating point!)
    psd6_exact = [0] * 683
    for idx_b, (k_b, sparse_rows) in enumerate(m6_blocks):
        R_rows = cert["R_m6_int"][idx_b]
        if not R_rows:
            continue
        require(len(R_rows[0]) == k_b, f"R_m6_int block {idx_b} column mismatch")
        Z_int = gram_from_R_int(R_rows)
        for j in range(683):
            s = 0
            for (r, c), cnt in sparse_rows[j].items():
                s += cnt * Z_int[r][c]
            psd6_exact[j] += s

    # 2. Load Tier-1 table & accumulate exact Tier-2 + Tier-3 contributions
    t1_path = os.path.join(tables_dir, "m7_tier1_data.bin")
    t2_path = os.path.join(tables_dir, "m7_tier2_blocks.bin")
    t3_path = os.path.join(tables_dir, "m7_tier3_blocks.bin")
    n7, part_id, c22, c211, sub6, zar_all = load_tier1_bin(t1_path)

    here = os.path.dirname(os.path.abspath(__file__))
    lib_path = os.path.join(here, "exact_m7_eval.so")
    if not os.path.exists(lib_path):
        lib_path = os.path.join(tables_dir, "exact_m7_eval.so")
    if (not pure_python) and os.path.exists(lib_path):
        psd_t23 = accum_t23_c_fast(lib_path, t2_path, t3_path, cert, n7)
        engine = "C __int128 + Python int (m6 pure Python int)"
    else:
        psd_t23 = [0] * n7
        accum_t2_pure_python(t2_path, cert["R_t2_int"], psd_t23)
        accum_t3_pure_python(t3_path, cert["t3_exact"], psd_t23)
        engine = "100% pure Python arbitrary-precision int"

    # 3. Exact arbitrary-precision minimum slack over ALL 164,909 flags
    min_slack_p = [None] * 8
    active_z_idx = [r for r in range(N_ZAR) if MZ_int[r] > 0]
    obj_mult = 1728 * 6 * S2  # (60480 / 35) * 6 * S2
    for f_id in range(n7):
        p = part_id[f_id]
        s6 = sub6[f_id]
        psd_m6 = (psd6_exact[s6[0]] + psd6_exact[s6[1]] + psd6_exact[s6[2]] +
                  psd6_exact[s6[3]] + psd6_exact[s6[4]] + psd6_exact[s6[5]] + psd6_exact[s6[6]])
        z_sum = 0
        if active_z_idx:
            zrow = zar_all[f_id]
            for r in active_z_idx:
                z_sum += zrow[r] * MZ_int[r]
        slack = obj_mult * (c22[f_id] + c211[f_id]) + D_COMMON * Y_int[p] - D_COMMON * z_sum - psd_m6 - psd_t23[f_id]
        if min_slack_p[p] is None or slack < min_slack_p[p]:
            min_slack_p[p] = slack

    part_weights = []
    for a, b, c in PARTS_7:
        mult = math.factorial(7) // (math.factorial(a) * math.factorial(b) * math.factorial(c))
        dperms = len(set(itertools.permutations((a, b, c))))
        part_weights.append(mult * dperms)
    require(sum(part_weights) == 3**7, "Partition weights do not sum to 3^7")

    num_clipped = 0
    num_unclipped = 0
    for p in range(8):
        num_clipped += part_weights[p] * (-D_COMMON * Y_int[p] + min(0, min_slack_p[p]))
        num_unclipped += part_weights[p] * (-D_COMMON * Y_int[p] + min_slack_p[p])

    lb_clipped = Fraction(num_clipped, (3**7) * D_TOT)
    lb_unclipped = Fraction(num_unclipped, (3**7) * D_TOT)

    def trunc_dec10(frac):
        scale = 10**10
        if frac < 0:
            q = (-frac.numerator * scale) // frac.denominator
            return f"-{q // scale}.{q % scale:010d}"
        q = (frac.numerator * scale) // frac.denominator
        return f"{q // scale}.{q % scale:010d}"

    result = {
        "certificate": os.path.basename(cert_path),
        "mode": mode,
        "engine": engine,
        "elapsed_sec": round(time.time() - t0, 2),
        "active_zar": {str(r): str(Fraction(MZ_int[r], S2)) for r in active_z_idx},
        "min_slack_numerators": min_slack_p,
        "lb_clipped_exact": f"{lb_clipped.numerator}/{lb_clipped.denominator}",
        "lb_clipped_dec10": trunc_dec10(lb_clipped),
        "lb_unclipped_exact": f"{lb_unclipped.numerator}/{lb_unclipped.denominator}",
        "lb_unclipped_dec10": trunc_dec10(lb_unclipped),
    }

    if active_z_idx == [1]:
        # Balogh et al. (arXiv:2610.25204) unconditional corollary without Zarankiewicz:
        # cr(K_{n,n}) >= 0.96936 Z(n,n) + o(n^4) => expected G1 >= -(560/3) * (1 - 0.96936)
        mz1 = Fraction(MZ_int[1], S2)
        pen = mz1 * Fraction(560, 3) * (1 - Fraction(96936, 100000))
        lb_b_clip = lb_clipped - pen
        lb_b_unclip = lb_unclipped - pen
        result["balogh_096936_clipped_exact"] = f"{lb_b_clip.numerator}/{lb_b_clip.denominator}"
        result["balogh_096936_clipped_dec10"] = trunc_dec10(lb_b_clip)
        result["balogh_096936_unclipped_exact"] = f"{lb_b_unclip.numerator}/{lb_b_unclip.denominator}"
        result["balogh_096936_unclipped_dec10"] = trunc_dec10(lb_b_unclip)

    return result


def main():
    ap = argparse.ArgumentParser(description="Verify Phase 2 exact rational m=7 certificates.")
    ap.add_argument("--tables-dir", default="../build", help="Directory containing m7_tier1_data.bin, m7_tier2_blocks.bin, m7_tier3_blocks.bin")
    ap.add_argument("--pure-python", action="store_true", help="Disable C __int128 fast path and run 100% pure Python int")
    ap.add_argument("certs", nargs="*", default=["pure7.json", "merged7.json"])
    args = ap.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))
    cert_dir = os.path.join(os.path.dirname(here), "certificates")
    atlas6_path = os.path.join(cert_dir, "atlas6.json")
    if not os.path.exists(atlas6_path):
        atlas6_path = os.path.join(here, "atlas6.json")
    if os.path.isabs(args.tables_dir):
        tables_dir = args.tables_dir
    elif os.path.isdir(args.tables_dir):
        tables_dir = os.path.abspath(args.tables_dir)
    else:
        tables_dir = os.path.abspath(os.path.join(here, args.tables_dir))

    t0 = time.time()
    m6_blocks = build_exact_m6_s4_l5_counts(atlas6_path)
    print(f"Reconstructed 6 lifted m=6 (s=4, l=5) integer tables from atlas6.json in {time.time()-t0:.2f}s (ZERO floats).", flush=True)

    expected_path = os.path.join(cert_dir, "expected.json")
    if not os.path.exists(expected_path):
        expected_path = os.path.join(here, "expected.json")
    expected_data = None
    if os.path.exists(expected_path):
        with open(expected_path, "r", encoding="utf-8") as ef:
            expected_data = json.load(ef)

    results = []
    for cname in args.certs:
        if os.path.isabs(cname) or os.path.exists(cname):
            cpath = os.path.abspath(cname)
        elif os.path.exists(os.path.join(cert_dir, cname)):
            cpath = os.path.join(cert_dir, cname)
        else:
            cpath = os.path.join(here, cname)
        res = verify_certificate(cpath, atlas6_path, tables_dir, m6_blocks=m6_blocks, pure_python=args.pure_python)
        exp_certs = expected_data.get("certificates", expected_data) if expected_data else {}
        if res["certificate"] in exp_certs:
            exp = exp_certs[res["certificate"]]
            for k_exp in ("lb_clipped_exact", "lb_unclipped_exact", "balogh_096936_clipped_exact", "balogh_096936_unclipped_exact"):
                if k_exp in exp:
                    _req(res.get(k_exp) == exp[k_exp], f"Mismatch vs expected.json for {res['certificate']} {k_exp}: got {res.get(k_exp)} != {exp[k_exp]}")
        results.append(res)
        print("=" * 72)
        print(f"VERIFIED {res['certificate']} ({res['mode']}) in {res['elapsed_sec']}s [{res['engine']}]")
        print(f"  Active Zarankiewicz: {res['active_zar']}")
        print(f"  Exact clipped LB   = {res['lb_clipped_exact']} ({res['lb_clipped_dec10']})")
        print(f"  Exact unclipped LB = {res['lb_unclipped_exact']} ({res['lb_unclipped_dec10']})")
        if "balogh_096936_clipped_exact" in res:
            print(f"  Balogh et al. (0.96936, no Zar) clipped   = {res['balogh_096936_clipped_exact']} ({res['balogh_096936_clipped_dec10']})")
            print(f"  Balogh et al. (0.96936, no Zar) unclipped = {res['balogh_096936_unclipped_exact']} ({res['balogh_096936_unclipped_dec10']})")
        print("=" * 72, flush=True)


if __name__ == "__main__":
    main()
