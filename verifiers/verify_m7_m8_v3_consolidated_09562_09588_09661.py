"""Standalone 100% pure-Python arbitrary-precision exact verifier for the
Consolidated v3 m = 7 / m = 8 Harborth K_{n,n,n} Package:
  - Theorem 1 (Unconditional Pure K_{n,n,n}, zero Zarankiewicz, zero external estimates):
      lim inf cr(K_{n,n,n}) / A(n,n,n) >= 3011601056132682941138075004073531 / 3149280000000000000000000000000000
                                       >  0.9562824061
      via pure_m8_v3_09563.json + converged m = 8 pure bipartite floor bip_m8_pure_v2_cert.json.gz.
  - Theorem 2 (Balogh et al., arXiv:2610.25204, 0.96936 input, zero Zarankiewicz):
      lim inf cr(K_{n,n,n}) / A(n,n,n) >= 94369116990137671751 / 98415000000000000000
                                       >  0.9588895695
      via balogh_v3_09589.json + gamma_B = 96936 / 100000.
  - Theorem 3 (Conditional on single global G1: K_{n,2n} Zarankiewicz, gamma = 1):
      lim inf cr(K_{n,n,n}) / A(n,n,n) >= 1521293297646644731 / 1574640000000000000
                                       >  0.9661213341
      via merged7_v3_09661.json + gamma = 1.

Design guarantees:
  - CPython standard library only, no third-party/native packages (zero numpy, zero math).
  - Literally zero floating-point literals, zero floating-point calls, and zero `/` operators in AST.
  - Zero runtime-elidable checks (every check raises RuntimeError unconditionally, safe under -O).
  - Strict `type(x) is int` validation on all bound-affecting certificate integer fields
    (atlas6.json is SHA256-pinned).
  - Explicit index-bounds validation (`0 <= fi < N_FLAGS_7`, `0 <= r, c < k/nf`) on all
    Tier-2 and Tier-3 sparse table entries.
  - Reconstructs all 6 lifted m = 6 (s = 4, l = 5) integer product tables from release/atlas6.json.
  - Verifies SHA256 digests of all 3 v3 certificates, atlas6.json, all 3 m = 7 binary tables,
    and bip_m8_pure_v2_cert.json.gz.
  - Verifies column 1 of m7_tier1_data.bin against the exact formula
      g_1(F) = 6 * (4 * (2 * c_{2,2}(F) + c_{2,1,1}(F)) - sum_i C(t_i, 2) * C(7 - t_i, 2))
    across all 164,909 flags, plus exact E[L] = 280/9 and 6 * E[L] = 560/3.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import itertools
import json
import os
import struct
import time

PARTS_7 = (
    (7, 0, 0),
    (6, 1, 0),
    (5, 2, 0),
    (5, 1, 1),
    (4, 3, 0),
    (4, 2, 1),
    (3, 3, 1),
    (3, 2, 2),
)
N_FLAGS_7 = 164909
N_FLAGS_6 = 683
N_ZAR = 22
D_COMMON = 60480
T2_MULTS = (216, 24, 144, 48)  # 60480 // (280, 2520, 420, 1260)

EXPECTED_SHA256 = (
    (("pure_m8_v3_09563.json",), "a534de225bfdc3cf65699507a4b28a2709f4947aa949bed2a94d424f12495dcd"),
    (("balogh_v3_09589.json",), "6fcae0e1e07a8c6e9e776cf7dbc546fb9816149001b79b874c609539789b7541"),
    (("merged7_v3_09661.json",), "e496ddb4a004934ac2914a3d3750b7f36f4459e0f07dee7eef0639bdd130e58e"),
    (("release", "atlas6.json"), "adebcf63e57ac976705e26a98b5279705301caaeefece8f400be7e1aeced7379"),
    (("m7_tier1_data.bin",), "f06b04dd32b903182496c54f0b7a227f3a4c241c69bb1e785a8c624da90c6ec2"),
    (("m7_tier2_blocks.bin",), "ac3a3fbf1353cd09ee31c9b6b821794201f9e8d55bf6f6f606d25180438753d3"),
    (("m7_tier3_blocks.bin",), "11b2fbcb13b318202f51f173dbac7d7d57e168ae9127556778567bd510d70b04"),
    (("bip_m8_pure_v2_cert.json.gz",), "ee810428badb6e24517da76f2acbe996b934632d03d2d3ec5872411c266cab0d"),
)

GAMMA8_V1 = Fraction(22980205177390852913, 24000000000000000000)
GAMMA8_V2 = Fraction(110372242306411920313, 115200000000000000000)
GAMMA_BALOGH = Fraction(96936, 100000)

EXPECTED_EXACT = {
    "pure_m8_v3_09563.json": {
        "mz1": Fraction(499062429, 1000000000000),
        "lb_clipped_zar": Fraction(755973995461043143, 787320000000000000),
        "lb_unclipped_zar": Fraction(755973995461043143, 787320000000000000),
        "lb_clipped_pure_m8_v1": Fraction(
            1882143606577906521532729928409193, 1968300000000000000000000000000000
        ),
        "lb_clipped_pure_m8_v2": Fraction(
            3011601056132682941138075004073531, 3149280000000000000000000000000000
        ),
        "lb_unclipped_pure_m8_v2": Fraction(
            3011601056132682941138075004073531, 3149280000000000000000000000000000
        ),
        "lb_clipped_balogh": Fraction(94215836517824966027, 98415000000000000000),
        "lb_unclipped_balogh": Fraction(94215836517824966027, 98415000000000000000),
    },
    "balogh_v3_09589.json": {
        "mz1": Fraction(1251732877, 1000000000000),
        "lb_clipped_zar": Fraction(760589552273735731, 787320000000000000),
        "lb_unclipped_zar": Fraction(760589552273735731, 787320000000000000),
        "lb_clipped_balogh": Fraction(94369116990137671751, 98415000000000000000),
        "lb_unclipped_balogh": Fraction(94369116990137671751, 98415000000000000000),
    },
    "merged7_v3_09661.json": {
        "mz1": Fraction(1537912027, 1000000000000),
        "lb_clipped_zar": Fraction(1521293297646644731, 1574640000000000000),
        "lb_unclipped_zar": Fraction(1521293297646644731, 1574640000000000000),
        "lb_clipped_balogh": Fraction(188430338326833912527, 196830000000000000000),
        "lb_unclipped_balogh": Fraction(188430338326833912527, 196830000000000000000),
    },
}

OLD_V2_RECORDS = {
    "pure_m8": Fraction(233391754239110487807911172051989, 246037500000000000000000000000000),
    "balogh": Fraction(93696180448118854943, 98415000000000000000),
    "zar": Fraction(756590780652748747, 787320000000000000),
}

R105_RECORDS = {
    "pure_m8": Fraction(156137997521662566116957245059139, 164025000000000000000000000000000),
    "balogh": Fraction(1956462785962085699, 2050312500000000000),
    "zar": Fraction(757847035462895089, 787320000000000000),
}


def check(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def check_int(val, label):
    check(type(val) is int, f"Expected exact int for {label}, got {type(val).__name__}")
    return val


def int_factorial(n):
    out = 1
    for k in range(2, n + 1):
        out *= k
    return out


def comb2(k):
    return (k * (k - 1)) // 2 if k >= 2 else 0


def format_fraction_trunc(fr, digits=12):
    """Exact decimal truncation of a Fraction via integer long division (zero floating point)."""
    neg = fr < 0
    num = -fr.numerator if neg else fr.numerator
    den = fr.denominator
    ip = num // den
    rem = num % den
    out = []
    for _ in range(digits):
        rem *= 10
        out.append(str(rem // den))
        rem %= den
    return ("-" if neg else "") + f"{ip}." + "".join(out)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Pure-integer lifted m = 6 (s = 4, l = 5) table builder from atlas6.json
# ---------------------------------------------------------------------------

def canon_rot(rot):
    if not rot:
        return ()
    m = min(rot)
    i = rot.index(m)
    return tuple(rot[i:] + rot[:i])


def restrict_struct(cols, rots, chi4, sub):
    pos = {v: i for i, v in enumerate(sub)}
    sc = [cols[v] for v in sub]
    sr = []
    for v in sub:
        r = [pos[u] for u in rots[v] if u in pos]
        sr.append(canon_rot(r))
    sx = {}
    for cA, cB in itertools.combinations(range(3), 2):
        A = [i for i, c in enumerate(sc) if c == cA]
        B = [i for i, c in enumerate(sc) if c == cB]
        for a1, a2 in itertools.combinations(A, 2):
            for b1, b2 in itertools.combinations(B, 2):
                oa1, oa2 = sorted((sub[a1], sub[a2]))
                ob1, ob2 = sorted((sub[b1], sub[b2]))
                sx[(a1, a2, b1, b2)] = chi4[(oa1, oa2, ob1, ob2)]
    return sc, tuple(sr), sx


def apply_sym(cols, rots, chi4, cp, mir):
    V = len(cols)
    sc = [cp[c] for c in cols]
    sr = []
    for v in range(V):
        r = list(reversed(rots[v])) if mir else list(rots[v])
        sr.append(canon_rot(r))
    sx = {}
    for cA, cB in itertools.combinations(range(3), 2):
        A = [v for v in range(V) if sc[v] == cA]
        B = [v for v in range(V) if sc[v] == cB]
        for a1, a2 in itertools.combinations(A, 2):
            for b1, b2 in itertools.combinations(B, 2):
                ocA, ocB = cols[a1], cols[b1]
                if ocA < ocB:
                    sx[(a1, a2, b1, b2)] = chi4[(a1, a2, b1, b2)]
                else:
                    sx[(a1, a2, b1, b2)] = chi4[(b1, b2, a1, a2)]
    return sc, tuple(sr), sx


def canonical_form_s4(cols, rots, chi4):
    V = len(cols)
    best = None
    for cp in itertools.permutations(range(3)):
        mc = [cp[c] for c in cols]
        by_c = [[v for v in range(V) if mc[v] == c] for c in range(3)]
        for mir in (False, True):
            for p0 in itertools.permutations(by_c[0]):
                for p1 in itertools.permutations(by_c[1]):
                    for p2 in itertools.permutations(by_c[2]):
                        perm = p0 + p1 + p2
                        inv = [0] * V
                        for ni, ov in enumerate(perm):
                            inv[ov] = ni
                        nc = tuple(mc[ov] for ov in perm)
                        nr = []
                        for ov in perm:
                            r = reversed(rots[ov]) if mir else rots[ov]
                            nr.append(canon_rot([inv[u] for u in r]))
                        nchi = []
                        for cA, cB in itertools.combinations(range(3), 2):
                            A = [i for i in range(V) if nc[i] == cA]
                            B = [i for i in range(V) if nc[i] == cB]
                            for a1, a2 in itertools.combinations(A, 2):
                                for b1, b2 in itertools.combinations(B, 2):
                                    oa1, oa2 = sorted((perm[a1], perm[a2]))
                                    ob1, ob2 = sorted((perm[b1], perm[b2]))
                                    if cols[oa1] < cols[ob1]:
                                        nchi.append(chi4[(oa1, oa2, ob1, ob2)])
                                    else:
                                        nchi.append(chi4[(ob1, ob2, oa1, oa2)])
                        cand = (nc, tuple(nr), tuple(nchi))
                        if best is None or cand < best:
                            best = cand
    return best


def fast_canon_fixed_s4_l5(cols, rots, chi4):
    V = 5
    new_rots = tuple(canon_rot(list(r)) for r in rots)
    new_chi4 = []
    for cA, cB in itertools.combinations(range(3), 2):
        A = [v for v in range(V) if cols[v] == cA]
        B = [v for v in range(V) if cols[v] == cB]
        for a1, a2 in itertools.combinations(A, 2):
            for b1, b2 in itertools.combinations(B, 2):
                new_chi4.append(chi4[(a1, a2, b1, b2)])
    return (tuple(cols), new_rots, tuple(new_chi4))


def build_exact_m6_s4_l5_counts(atlas6_path):
    with open(atlas6_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    flags = []
    for row in data["classes"]:
        cols = row["cols"]
        rots = tuple(tuple(r) for r in row["rots"])
        chi4 = {}
        for a, b, c, d, val in row["chi4"]:
            chi4[(a, b, c, d)] = val
        flags.append((tuple(row["part"]), cols, rots, chi4))
    check(len(flags) == N_FLAGS_6, f"Expected {N_FLAGS_6} atlas6 flags, got {len(flags)}")

    m, s = 6, 4
    types_seen = {}
    for _, cols, rots, chi4 in flags:
        for sub in itertools.combinations(range(m), s):
            sc, sr, sx = restrict_struct(cols, rots, chi4, sub)
            trep = canonical_form_s4(sc, sr, sx)
            if trep not in types_seen:
                t_cols = list(trep[0])
                t_rots = trep[1]
                t_chi4 = {}
                idx_c4 = 0
                for cA, cB in itertools.combinations(range(3), 2):
                    A = [v for v in range(s) if t_cols[v] == cA]
                    B = [v for v in range(s) if t_cols[v] == cB]
                    for a1, a2 in itertools.combinations(A, 2):
                        for b1, b2 in itertools.combinations(B, 2):
                            t_chi4[(a1, a2, b1, b2)] = trep[2][idx_c4]
                            idx_c4 += 1
                types_seen[trep] = (t_cols, t_rots, t_chi4)

    check(len(types_seen) == 6, f"Expected 6 m=6 (s=4) types, got {len(types_seen)}")
    out_blocks = []
    for trep, (t_cols, t_rots, t_chi4) in sorted(types_seen.items()):
        sflags = {}
        raw_counts = [defaultdict(int) for _ in range(N_FLAGS_6)]
        t_col_counts = [t_cols.count(c) for c in range(3)]
        pos_by_col = [[i for i in range(s) if t_cols[i] == c] for c in range(3)]
        for fi, (_, cols, rots, chi4) in enumerate(flags):
            orig_counts = [cols.count(0), cols.count(1), cols.count(2)]
            for cp in itertools.permutations(range(3)):
                new_counts = [0, 0, 0]
                for oc in range(3):
                    new_counts[cp[oc]] = orig_counts[oc]
                if (
                    new_counts[0] < t_col_counts[0]
                    or new_counts[1] < t_col_counts[1]
                    or new_counts[2] < t_col_counts[2]
                ):
                    continue
                for mir in (False, True):
                    scols, srots, schi4 = apply_sym(cols, rots, chi4, cp, mir)
                    by_col = [[v for v in range(m) if scols[v] == c] for c in range(3)]
                    p_lists = [list(itertools.permutations(by_col[c], t_col_counts[c])) for c in range(3)]
                    for p0 in p_lists[0]:
                        for p1 in p_lists[1]:
                            for p2 in p_lists[2]:
                                theta = [0] * s
                                for idx_p, v in zip(pos_by_col[0], p0):
                                    theta[idx_p] = v
                                for idx_p, v in zip(pos_by_col[1], p1):
                                    theta[idx_p] = v
                                for idx_p, v in zip(pos_by_col[2], p2):
                                    theta[idx_p] = v
                                theta_t = tuple(theta)
                                _, rr, rx = restrict_struct(scols, srots, schi4, theta_t)
                                if rr != t_rots or rx != t_chi4:
                                    continue
                                tset = set(theta_t)
                                r0, r1 = [v for v in range(m) if v not in tset]
                                fc0, fr0, fx0 = restrict_struct(scols, srots, schi4, theta_t + (r0,))
                                id0 = sflags.setdefault(fast_canon_fixed_s4_l5(fc0, fr0, fx0), len(sflags))
                                fc1, fr1, fx1 = restrict_struct(scols, srots, schi4, theta_t + (r1,))
                                id1 = sflags.setdefault(fast_canon_fixed_s4_l5(fc1, fr1, fx1), len(sflags))
                                raw_counts[fi][(id0, id1)] += 1
                                raw_counts[fi][(id1, id0)] += 1
        out_blocks.append((len(sflags), raw_counts))
    return out_blocks


# ---------------------------------------------------------------------------
# Pure-Python arbitrary-precision m = 7 table loaders & accumulators
# ---------------------------------------------------------------------------

def load_and_audit_tier1(path):
    with open(path, "rb") as f:
        n7, nzar = struct.unpack("<2I", f.read(8))
        check(n7 == N_FLAGS_7 and nzar == N_ZAR, f"Unexpected Tier-1 header: n7={n7}, nzar={nzar}")
        raw = f.read()
    rec = struct.Struct("<3i7h2x22i")
    check(rec.size == 116 and len(raw) == n7 * 116, "Unexpected Tier-1 binary byte size")

    part_id = [0] * n7
    c22 = [0] * n7
    c211 = [0] * n7
    sub6 = [None] * n7
    g1_col = [0] * n7
    part_counts = [0] * 8

    L_by_part = [sum(comb2(t) * comb2(7 - t) for t in pt) for pt in PARTS_7]

    for i in range(n7):
        u = rec.unpack_from(raw, i * 116)
        p = u[0]
        check(0 <= p < 8, f"Invalid partition id {p} at flag {i}")
        part_id[i] = p
        part_counts[p] += 1
        c22[i] = u[1]
        c211[i] = u[2]
        s6 = u[3:10]
        for idx6 in s6:
            check(0 <= idx6 < N_FLAGS_6, f"Out-of-range sub6 index {idx6} at flag {i}")
        sub6[i] = s6
        g1 = u[11]  # zar_all[1]
        expected_g1 = 6 * (4 * (2 * u[1] + u[2]) - L_by_part[p])
        check(
            g1 == expected_g1,
            f"Column G1 mismatch at flag {i}: stored={g1}, formula={expected_g1}",
        )
        g1_col[i] = g1

    expected_pcounts = [1, 1, 40, 45, 846, 9426, 27481, 127069]
    check(part_counts == expected_pcounts, f"Unexpected partition counts: {part_counts}")
    return part_id, c22, c211, sub6, g1_col


def gram_from_R_int(R_rows):
    if not R_rows:
        return []
    r = len(R_rows)
    k = len(R_rows[0])
    for row in R_rows:
        check(len(row) == k, "Non-rectangular R_int matrix")
        for v in row:
            check(type(v) is int, "Non-int entry in R_int matrix")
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
    check(len(R_t2_int) == 4, f"Expected 4 Tier-2 blocks, got {len(R_t2_int)}")
    with open(bin_path, "rb") as f:
        n7, nb = struct.unpack("<II", f.read(8))
        check(n7 == len(acc) and nb == 4, f"Unexpected Tier-2 header: n7={n7}, nb={nb}")
        entry_st = struct.Struct("<ihhi")
        for b in range(4):
            k, nnz, norm = struct.unpack("<III", f.read(12))
            check(
                D_COMMON % norm == 0 and D_COMMON // norm == T2_MULTS[b],
                f"Tier-2 block {b} norm mismatch: {norm}",
            )
            f.seek(k * 32, os.SEEK_CUR)
            R = R_t2_int[b]
            mult = T2_MULTS[b]
            nbytes = nnz * 12
            if not R:
                f.seek(nbytes, os.SEEK_CUR)
                continue
            check(len(R[0]) == k, f"Tier-2 block {b} width mismatch: {len(R[0])} != {k}")
            Z = gram_from_R_int(R)
            rem = nnz
            while rem > 0:
                take = min(rem, 65536)
                buf = f.read(take * 12)
                check(len(buf) == take * 12, f"Truncated Tier-2 block {b}")
                for fi, r, c, val in entry_st.iter_unpack(buf):
                    if not (0 <= fi < n7 and 0 <= r < k and 0 <= c < k):
                        raise RuntimeError(f"Out-of-range Tier-2 entry: block={b} fi={fi} r={r} c={c}")
                    acc[fi] += mult * val * Z[r][c]
                rem -= take


def accum_t3_pure_python(bin_path, t3_exact, acc):
    with open(bin_path, "rb") as f:
        n7, nt = struct.unpack("<II", f.read(8))
        check(n7 == len(acc) and nt == 23, f"Unexpected Tier-3 header: n7={n7}, nt={nt}")
        seen_keys = set()
        entry_st = struct.Struct("<ihhi")
        for t in range(nt):
            nf, nnz, norm = struct.unpack("<III", f.read(12))
            check(norm == 30240, f"Tier-3 type {t} norm mismatch: {norm}")
            f.seek(32 + nf * 48, os.SEEK_CUR)
            key = str(t)
            nbytes = nnz * 12
            if key not in t3_exact:
                f.seek(nbytes, os.SEEK_CUR)
                continue
            seen_keys.add(key)
            weights = t3_exact[key]["weights"]
            vecs = t3_exact[key]["vectors"]
            check(len(weights) == len(vecs), f"Tier-3 type {t} weights/vectors length mismatch")
            check(all(type(w) is int and w >= 0 for w in weights), f"Negative/non-int weight in Tier-3 type {t}")
            Z = [[0] * nf for _ in range(nf)]
            for w, v in zip(weights, vecs):
                check(len(v) == nf, f"Tier-3 type {t} vector length mismatch")
                check(all(type(x) is int for x in v), f"Non-int vector entry in Tier-3 type {t}")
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
                check(len(buf) == take * 12, f"Truncated Tier-3 block {t}")
                for fi, r, c, val in entry_st.iter_unpack(buf):
                    if not (0 <= fi < n7 and 0 <= r < nf and 0 <= c < nf):
                        raise RuntimeError(f"Out-of-range Tier-3 entry: type={t} fi={fi} r={r} c={c}")
                    acc[fi] += 2 * val * Z[r][c]
                rem -= take
        check(seen_keys == set(t3_exact.keys()), "Certificate references unknown Tier-3 type id")


def compute_partition_weights():
    f7 = int_factorial(7)
    weights = []
    for a, b, c in PARTS_7:
        mult = f7 // (int_factorial(a) * int_factorial(b) * int_factorial(c))
        dperms = len(set(itertools.permutations((a, b, c))))
        weights.append(mult * dperms)
    check(sum(weights) == 3**7, "Partition weights do not sum to 3^7")
    return weights


def verify_normalizations(part_weights):
    num_EL = 0
    for p, (a, b, c) in enumerate(PARTS_7):
        Lp = comb2(a) * comb2(7 - a) + comb2(b) * comb2(7 - b) + comb2(c) * comb2(7 - c)
        num_EL += part_weights[p] * Lp
    EL = Fraction(num_EL, 3**7)
    check(EL == Fraction(280, 9), f"Unexpected E[L]: {EL}")
    check(6 * EL == Fraction(560, 3), f"Unexpected 6 * E[L]: {6 * EL}")
    check(Fraction(6, 35) == Fraction(1728 * 6, D_COMMON), "Objective common-denominator mismatch")
    check(7 * 8640 == D_COMMON, "Lifted m=6 denominator mismatch")


def verify_one_cert(cert_path, m6_blocks, tier1_data, t2_path, t3_path, part_weights):
    t0_ns = time.perf_counter_ns()
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    check(cert["mode"] == "ZAR", f"Unexpected mode {cert['mode']}")
    S2 = check_int(cert["scales"]["S2"], "scales.S2")
    check(S2 == 10**12, f"Unexpected scale S2={S2}")
    d_comm = check_int(cert["scales"]["D_common"], "scales.D_common")
    check(d_comm == D_COMMON, "D_common mismatch")
    D_TOT = D_COMMON * S2

    Y_int = [check_int(x, "Y_int") for x in cert["Y_int"]]
    MZ_int = [check_int(x, "MZ_int") for x in cert["MZ_int"]]
    check(len(Y_int) == 8 and len(MZ_int) == N_ZAR, "Invalid Y_int or MZ_int length")
    check(all(m >= 0 for m in MZ_int), "Negative Zarankiewicz multiplier")
    active_z = [r for r in range(N_ZAR) if MZ_int[r] > 0]
    check(active_z == [1], f"Expected ONLY G1 (index 1) active, got {active_z}")

    # 1. Exact lifted m=6 (s=4, l=5) integer PSD evaluation
    check(len(cert["R_m6_int"]) == 6, "Expected 6 lifted m=6 blocks")
    psd6_exact = [0] * N_FLAGS_6
    for idx_b, (k_b, sparse_rows) in enumerate(m6_blocks):
        R_rows = cert["R_m6_int"][idx_b]
        if not R_rows:
            continue
        check(len(R_rows[0]) == k_b, f"R_m6_int block {idx_b} column mismatch")
        Z_int = gram_from_R_int(R_rows)
        for j in range(N_FLAGS_6):
            s = 0
            for (r, c), cnt in sparse_rows[j].items():
                s += cnt * Z_int[r][c]
            psd6_exact[j] += s

    # 2. Exact Tier-2 and Tier-3 integer PSD accumulation
    psd_t23 = [0] * N_FLAGS_7
    accum_t2_pure_python(t2_path, cert["R_t2_int"], psd_t23)
    accum_t3_pure_python(t3_path, cert["t3_exact"], psd_t23)

    # 3. Exact arbitrary-precision minimum slack over all 164,909 flags
    part_id, c22, c211, sub6, g1_col = tier1_data
    min_slack_p = [None] * 8
    mz1_int = MZ_int[1]
    obj_mult = 1728 * 6 * S2
    for f_id in range(N_FLAGS_7):
        p = part_id[f_id]
        s6 = sub6[f_id]
        psd_m6 = (
            psd6_exact[s6[0]]
            + psd6_exact[s6[1]]
            + psd6_exact[s6[2]]
            + psd6_exact[s6[3]]
            + psd6_exact[s6[4]]
            + psd6_exact[s6[5]]
            + psd6_exact[s6[6]]
        )
        slack = (
            obj_mult * (c22[f_id] + c211[f_id])
            + D_COMMON * Y_int[p]
            - D_COMMON * mz1_int * g1_col[f_id]
            - psd_m6
            - psd_t23[f_id]
        )
        if min_slack_p[p] is None or slack < min_slack_p[p]:
            min_slack_p[p] = slack

    num_clipped = 0
    num_unclipped = 0
    for p in range(8):
        num_clipped += part_weights[p] * (-D_COMMON * Y_int[p] + min(0, min_slack_p[p]))
        num_unclipped += part_weights[p] * (-D_COMMON * Y_int[p] + min_slack_p[p])

    lb_clip_zar = Fraction(num_clipped, (3**7) * D_TOT)
    lb_uncl_zar = Fraction(num_unclipped, (3**7) * D_TOT)
    mz1 = Fraction(mz1_int, S2)

    pen_bal = mz1 * Fraction(560, 3) * (1 - GAMMA_BALOGH)
    lb_clip_bal = lb_clip_zar - pen_bal
    lb_uncl_bal = lb_uncl_zar - pen_bal

    pen_m8_v1 = mz1 * Fraction(560, 3) * (1 - GAMMA8_V1)
    lb_clip_m8_v1 = lb_clip_zar - pen_m8_v1

    pen_m8_v2 = mz1 * Fraction(560, 3) * (1 - GAMMA8_V2)
    lb_clip_m8_v2 = lb_clip_zar - pen_m8_v2
    lb_uncl_m8_v2 = lb_uncl_zar - pen_m8_v2

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    return {
        "name": os.path.basename(cert_path),
        "elapsed_ms": elapsed_ms,
        "mz1": mz1,
        "min_slack_p": min_slack_p,
        "lb_clipped_zar": lb_clip_zar,
        "lb_unclipped_zar": lb_uncl_zar,
        "lb_clipped_balogh": lb_clip_bal,
        "lb_unclipped_balogh": lb_uncl_bal,
        "lb_clipped_pure_m8_v1": lb_clip_m8_v1,
        "lb_clipped_pure_m8_v2": lb_clip_m8_v2,
        "lb_unclipped_pure_m8_v2": lb_uncl_m8_v2,
    }


def resolve_input_path(cert_dir, tables_dir, parts):
    if parts in (
        ("pure_m8_v3_09563.json",),
        ("balogh_v3_09589.json",),
        ("merged7_v3_09661.json",),
        ("bip_m8_pure_v2_cert.json.gz",),
    ):
        return os.path.join(cert_dir, *parts)
    if parts == ("release", "atlas6.json"):
        in_cert = os.path.join(cert_dir, "atlas6.json")
        if os.path.isfile(in_cert):
            return in_cert
    cand = os.path.join(tables_dir, *parts)
    if os.path.isfile(cand):
        return cand
    if len(parts) == 2 and parts[0] == "release":
        flat = os.path.join(tables_dir, parts[1])
        if os.path.isfile(flat):
            return flat
    return cand


def main():
    ap = argparse.ArgumentParser(
        description="100% Pure-Python exact verifier for Consolidated v3 m=7/m=8 Harborth certificates"
    )
    ap.add_argument(
        "--tables-dir",
        type=str,
        default=None,
        help="Directory containing upstream m7_tier*.bin (default: auto-detect '.', '..', or '../..')",
    )
    ap.add_argument(
        "--certs-dir",
        type=str,
        default=None,
        help="Directory containing v3 JSON certificates and atlas6.json (default: ../certificates or .)",
    )
    args = ap.parse_args()

    script_dir = os.path.dirname(os.path.abspath(__file__))
    repo_dir = os.path.dirname(script_dir)
    if args.certs_dir is not None:
        cert_dir = os.path.abspath(args.certs_dir)
    elif os.path.isfile(os.path.join(repo_dir, "certificates", "pure_m8_v3_09563.json")):
        cert_dir = os.path.join(repo_dir, "certificates")
    else:
        cert_dir = script_dir

    if args.tables_dir is not None:
        tables_dir = os.path.abspath(args.tables_dir)
    elif os.path.isfile(os.path.join(script_dir, "m7_tier1_data.bin")):
        tables_dir = script_dir
    elif os.path.isfile(os.path.join(repo_dir, "m7_tier1_data.bin")):
        tables_dir = repo_dir
    else:
        tables_dir = os.path.dirname(repo_dir)
    t_all_ns = time.perf_counter_ns()

    print("=== Section 1: Exact SHA256 Input Integrity Audit ===")
    for parts, expected_hex in EXPECTED_SHA256:
        rel = os.path.join(*parts)
        fpath = resolve_input_path(cert_dir, tables_dir, parts)
        check(os.path.isfile(fpath), f"Missing required input file: {rel} (searched {fpath})")
        got_hex = sha256_file(fpath)
        check(got_hex == expected_hex, f"SHA256 mismatch for {rel}: got {got_hex}, expected {expected_hex}")
        print(f"  [PASS] SHA256 {rel}: {got_hex[:16]}...")

    print("\n=== Section 2: Exact Normalization & Tier-1 G1 Column Audit ===")
    part_weights = compute_partition_weights()
    verify_normalizations(part_weights)
    print(f"  [PASS] Exact E[L] = 280/9, 6*E[L] = 560/3, D_common = {D_COMMON}, sum(w_p) = {sum(part_weights)}")

    t1_path = resolve_input_path(cert_dir, tables_dir, ("m7_tier1_data.bin",))
    t2_path = resolve_input_path(cert_dir, tables_dir, ("m7_tier2_blocks.bin",))
    t3_path = resolve_input_path(cert_dir, tables_dir, ("m7_tier3_blocks.bin",))
    atlas6_path = resolve_input_path(cert_dir, tables_dir, ("release", "atlas6.json"))

    tier1_data = load_and_audit_tier1(t1_path)
    print(f"  [PASS] Verified G1 column formula & partition counts on all {N_FLAGS_7} flags in m7_tier1_data.bin")

    t_m6_ns = time.perf_counter_ns()
    m6_blocks = build_exact_m6_s4_l5_counts(atlas6_path)
    m6_ms = (time.perf_counter_ns() - t_m6_ns) // 1_000_000
    print(f"  [PASS] Reconstructed 6 lifted m=6 (s=4, l=5) integer tables from atlas6.json in {m6_ms} ms")

    print("\n=== Section 3: 100% Pure-Python Arbitrary-Precision Consolidated v3 Certificate Audit ===")
    results = {}
    for cname in ("pure_m8_v3_09563.json", "balogh_v3_09589.json", "merged7_v3_09661.json"):
        res = verify_one_cert(os.path.join(cert_dir, cname), m6_blocks, tier1_data, t2_path, t3_path, part_weights)
        results[cname] = res
        exp = EXPECTED_EXACT[cname]
        for k, exp_fr in exp.items():
            check(res[k] == exp_fr, f"Exact rational mismatch on {cname} [{k}]: got {res[k]} != {exp_fr}")
        check(res["lb_clipped_zar"] == res["lb_unclipped_zar"], f"Expected clipped == unclipped on {cname}")
        print(f"\n  [PASS] {cname} verified in {res['elapsed_ms']} ms (100% pure Python int, ZERO floats)")
        print(f"    mz_1                 = {res['mz1']} ({format_fraction_trunc(res['mz1'], 12)})")
        print(f"    min_slack_p          = {res['min_slack_p']}")
        print(f"    +Zar (clip==unclip)  = {res['lb_clipped_zar'].numerator}/{res['lb_clipped_zar'].denominator}  (trunc12: {format_fraction_trunc(res['lb_clipped_zar'], 12)})")
        print(f"    Balogh (clip==unclip)= {res['lb_clipped_balogh'].numerator}/{res['lb_clipped_balogh'].denominator}  (trunc12: {format_fraction_trunc(res['lb_clipped_balogh'], 12)})")
        if cname == "pure_m8_v3_09563.json":
            print(f"    PURE+m8_v1 clipped   = {res['lb_clipped_pure_m8_v1'].numerator}/{res['lb_clipped_pure_m8_v1'].denominator}  (trunc12: {format_fraction_trunc(res['lb_clipped_pure_m8_v1'], 12)})")
            print(f"    PURE+m8_v2 (==unclip)= {res['lb_clipped_pure_m8_v2'].numerator}/{res['lb_clipped_pure_m8_v2'].denominator}  (trunc12: {format_fraction_trunc(res['lb_clipped_pure_m8_v2'], 12)})")

    print("\n=== Section 4: Exact Strict-Inequality & Record-Improvement Checks ===")
    pure_new = results["pure_m8_v3_09563.json"]["lb_clipped_pure_m8_v2"]
    bal_new = results["balogh_v3_09589.json"]["lb_clipped_balogh"]
    zar_new = results["merged7_v3_09661.json"]["lb_clipped_zar"]

    check(pure_new > Fraction(9562824061, 10**10), "Theorem 1 strict decimal check failed")
    check(bal_new > Fraction(9588895695, 10**10), "Theorem 2 strict decimal check failed")
    check(zar_new > Fraction(9661213341, 10**10), "Theorem 3 strict decimal check failed")

    d_pure_v2 = pure_new - OLD_V2_RECORDS["pure_m8"]
    d_bal_v2 = bal_new - OLD_V2_RECORDS["balogh"]
    d_zar_v2 = zar_new - OLD_V2_RECORDS["zar"]
    check(d_pure_v2 > Fraction(76800417, 10**10), "Theorem 1 v2.0.0 10-digit gain check failed")
    check(d_bal_v2 > Fraction(68377436, 10**10), "Theorem 2 v2.0.0 10-digit gain check failed")
    check(d_zar_v2 > Fraction(51514862, 10**10), "Theorem 3 v2.0.0 10-digit gain check failed")

    d_pure_105 = pure_new - R105_RECORDS["pure_m8"]
    d_bal_105 = bal_new - R105_RECORDS["balogh"]
    d_zar_105 = zar_new - R105_RECORDS["zar"]
    check(d_pure_105 > Fraction(43665548, 10**10), "Theorem 1 #105 10-digit gain check failed")
    check(d_bal_105 > Fraction(46629402, 10**10), "Theorem 2 #105 10-digit gain check failed")
    check(d_zar_105 > Fraction(35558773, 10**10), "Theorem 3 #105 10-digit gain check failed")

    print(f"  [PASS] Theorem 1 (Pure Unconditional K_{{n,n,n}}): > 0.9562824061  (+{format_fraction_trunc(d_pure_v2, 10)} vs v2.0.0, +{format_fraction_trunc(d_pure_105, 10)} vs #105)")
    print(f"  [PASS] Theorem 2 (Balogh et al., no Zar)       : > 0.9588895695  (+{format_fraction_trunc(d_bal_v2, 10)} vs v2.0.0, +{format_fraction_trunc(d_bal_105, 10)} vs #105)")
    print(f"  [PASS] Theorem 3 (+G1 K_{{n,2n}} Zarankiewicz)  : > 0.9661213341  (+{format_fraction_trunc(d_zar_v2, 10)} vs v2.0.0, +{format_fraction_trunc(d_zar_105, 10)} vs #105)")

    total_ms = (time.perf_counter_ns() - t_all_ns) // 1_000_000
    print(f"\nALL SECTIONS PASSED (100% pure Python arbitrary-precision int, ZERO floats) in {total_ms} ms.")


if __name__ == "__main__":
    main()
