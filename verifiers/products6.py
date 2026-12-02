"""Pure-integer (zero-floating-point, zero-pickle) lifted m=6 (s=4, l=5) flag-product builder.
Reads atlas6.json and computes the exact integer count matrices (denominator 8640) for all 6
(s=4, l=5) rooted types in the exact canonical type and flag order used by pure7.json / merged7.json.
"""
import json
import itertools
from collections import defaultdict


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
                # chi4 is invariant under color relabeling and mirroring; lookup by original color order
                ocA, ocB = cols[a1], cols[b1]
                if ocA < ocB:
                    sx[(a1, a2, b1, b2)] = chi4[(a1, a2, b1, b2)]
                else:
                    sx[(a1, a2, b1, b2)] = chi4[(b1, b2, a1, a2)]
    return sc, tuple(sr), sx


def canonical_form_s4(cols, rots, chi4):
    """Canonical form of an unrooted 4-vertex flag up to color perms, vertex perms, and mirror."""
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
    """Canonical form of a 5-vertex flag with vertices 0..3 fixed (only 1 free vertex -> O(1))."""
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


def load_atlas6(atlas6_path):
    with open(atlas6_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    flags = []
    for row in data["classes"]:
        cols = row["cols"]
        rots = tuple(tuple(r) for r in row["rots"])
        chi4 = {}
        for a, b, c, d, val in row["chi4"]:
            chi4[(a, b, c, d)] = val
        part = tuple(row["part"])
        flags.append((part, cols, rots, chi4))
    if len(flags) != 683:
        raise RuntimeError(f"Expected 683 m=6 flags, got {len(flags)}")
    return flags


def build_exact_m6_s4_l5_counts(atlas6_path):
    """Return list of 6 tuples (k, sparse_rows) where sparse_rows[fi] is dict {(a, b): exact_int_count}
    with exact common denominator 8640 (ZERO floating-point operations anywhere).
    """
    flags = load_atlas6(atlas6_path)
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

    if len(types_seen) != 6:
        raise RuntimeError(f"Expected 6 s=4 types, got {len(types_seen)}")
    out_blocks = []
    for trep, (t_cols, t_rots, t_chi4) in sorted(types_seen.items()):
        sflags = {}
        raw_counts = [defaultdict(int) for _ in range(len(flags))]
        t_col_counts = [t_cols.count(c) for c in range(3)]
        pos_by_col = [[i for i in range(s) if t_cols[i] == c] for c in range(3)]

        for fi, (part, cols, rots, chi4) in enumerate(flags):
            # Note: atlas6 part is sorted descending, while cols has exact counts for colors 0,1,2
            orig_counts = [cols.count(0), cols.count(1), cols.count(2)]
            for cp in itertools.permutations(range(3)):
                new_counts = [0, 0, 0]
                for oc in range(3):
                    new_counts[cp[oc]] = orig_counts[oc]
                if (new_counts[0] < t_col_counts[0] or
                        new_counts[1] < t_col_counts[1] or
                        new_counts[2] < t_col_counts[2]):
                    continue
                for mir in (False, True):
                    scols, srots, schi4 = apply_sym(cols, rots, chi4, cp, mir)
                    by_col = [[v for v in range(m) if scols[v] == c] for c in range(3)]
                    p_lists = [list(itertools.permutations(by_col[c], t_col_counts[c])) for c in range(3)]
                    for p0 in p_lists[0]:
                        for p1 in p_lists[1]:
                            for p2 in p_lists[2]:
                                theta = [0] * s
                                for idx_p, v in zip(pos_by_col[0], p0): theta[idx_p] = v
                                for idx_p, v in zip(pos_by_col[1], p1): theta[idx_p] = v
                                for idx_p, v in zip(pos_by_col[2], p2): theta[idx_p] = v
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


if __name__ == "__main__":
    import os, time
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    atlas6_path = os.path.join(os.path.dirname(here), "certificates", "atlas6.json")
    if not os.path.exists(atlas6_path):
        atlas6_path = os.path.join(here, "atlas6.json")
    blocks = build_exact_m6_s4_l5_counts(atlas6_path)
    print("Built 6 exact integer m=6 (s=4, l=5) blocks in %.2fs: sizes=%s" % (
        time.time() - t0, [k for k, _ in blocks]))
