"""Standalone, zero-dependency, pure-Python stdlib exhaustive enumerator and completeness
certifier for all 683 admissible reduced m=6 topological flags of K_{n,n,n}.

For every one of the 7 tripartite color partitions of 6 vertices:
    (6,0,0), (5,1,0), (4,2,0), (4,1,1), (3,3,0), (3,2,1), (2,2,2),
this script exhaustively enumerates all cyclic rotation systems (modulo color-preserving
vertex permutations and global reflection on a highest-degree vertex) and all K_{2,2}
crossing-indicator bitmasks chi4 in {0,1}^m that admit a binary crossing assignment on
independent edge pairs satisfying:
  1. Good-drawing K_{2,2} rule: at most one of the two independent edge pairs crosses (sum = chi4);
  2. Good-drawing K_{2,1,1} rule: the two independent edge pairs sum to 1 iff the cyclic rotations
     at b and c give the same orientation on (a1, a2, c) and (a1, a2, b), else 0;
  3. Full Hanani-Tutte parity: R(z, z') = 0 (mod 2) for all pairs of basis cycles z, z'.

It then verifies a 100% exact 1-to-1 canonical match against certificates/atlas6.json (683/683).
Zero third-party imports, zero assert statements, zero floating-point proof arithmetic.
"""

import itertools
import json
import os
import time


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def edges_of(cols):
    V = len(cols)
    return [(i, j) for i in range(V) for j in range(i + 1, V) if cols[i] != cols[j]]


def cycle_space_basis(V, edges):
    """F_2 basis of cycle space Z_1(G; F_2) as list of integer bitmasks over edges."""
    pivots = {}
    basis = []
    for j, (u, v) in enumerate(edges):
        col = (1 << u) | (1 << v)
        vec = 1 << j
        while col:
            hb = col.bit_length() - 1
            if hb in pivots:
                pcol, pvec = pivots[hb]
                col ^= pcol
                vec ^= pvec
            else:
                pivots[hb] = (col, vec)
                break
        else:
            basis.append(vec)
    return basis


def canon_rot(rot):
    """Canonicalize cyclic tuple so its smallest vertex index comes first."""
    if not rot:
        return ()
    m = min(rot)
    i = rot.index(m)
    return rot[i:] + rot[:i]


def canonical_form(cols, rots, chi4_dict):
    """Canonical representative of (cols, rots, chi4_dict) modulo vertex relabeling,
    S_3 color permutation, and global spherical reflection."""
    V = len(cols)
    best = None
    for mir in (False, True):
        for cp in itertools.permutations(range(3)):
            new_cols_all = [cp[c] for c in cols]
            by_col = [[], [], []]
            for v in range(V):
                by_col[new_cols_all[v]].append(v)
            target_cols = (0,) * len(by_col[0]) + (1,) * len(by_col[1]) + (2,) * len(by_col[2])
            if best is not None and target_cols > best[0]:
                continue
            for p0 in itertools.permutations(by_col[0]):
                for p1 in itertools.permutations(by_col[1]):
                    for p2 in itertools.permutations(by_col[2]):
                        perm = p0 + p1 + p2
                        inv = [0] * V
                        for new_v, old_v in enumerate(perm):
                            inv[old_v] = new_v
                        new_rots = []
                        for new_v in range(V):
                            old_v = perm[new_v]
                            r = tuple(inv[u] for u in rots[old_v])
                            if mir:
                                r = r[::-1]
                            new_rots.append(canon_rot(r))
                        new_rots_t = tuple(new_rots)
                        if best is not None and (target_cols, new_rots_t) > (best[0], best[1]):
                            continue
                        new_chi4 = []
                        for cA, cB in itertools.combinations(range(3), 2):
                            A = [v for v in range(V) if target_cols[v] == cA]
                            B = [v for v in range(V) if target_cols[v] == cB]
                            for a1, a2 in itertools.combinations(A, 2):
                                for b1, b2 in itertools.combinations(B, 2):
                                    oa1, oa2 = sorted((perm[a1], perm[a2]))
                                    ob1, ob2 = sorted((perm[b1], perm[b2]))
                                    if cols[oa1] < cols[ob1]:
                                        val = chi4_dict[(oa1, oa2, ob1, ob2)]
                                    else:
                                        val = chi4_dict[(ob1, ob2, oa1, oa2)]
                                    new_chi4.append(val)
                        rep = (target_cols, new_rots_t, tuple(new_chi4))
                        if best is None or rep < best:
                            best = rep
    return best


def fast_admissible_checker(cols):
    """Precompute cycle basis and F_2 Hanani-Tutte linear system structure for `cols`."""
    V = len(cols)
    edges = edges_of(cols)
    E = len(edges)
    eidx = {e: i for i, e in enumerate(edges)}

    def get_e(u, v):
        return eidx[(u, v) if u < v else (v, u)]

    c4_blocks = []
    c4_keys = []
    for cA, cB in itertools.combinations(range(3), 2):
        A = [v for v in range(V) if cols[v] == cA]
        B = [v for v in range(V) if cols[v] == cB]
        for a1, a2 in itertools.combinations(A, 2):
            for b1, b2 in itertools.combinations(B, 2):
                p1 = tuple(sorted((get_e(a1, b1), get_e(a2, b2))))
                p2 = tuple(sorted((get_e(a1, b2), get_e(a2, b1))))
                c4_keys.append((a1, a2, b1, b2))
                c4_blocks.append((p1, p2))

    k211_blocks = []
    for cA in range(3):
        cB, cC = [c for c in range(3) if c != cA]
        A = [v for v in range(V) if cols[v] == cA]
        B = [v for v in range(V) if cols[v] == cB]
        C = [v for v in range(V) if cols[v] == cC]
        for a1, a2 in itertools.combinations(A, 2):
            for b in B:
                for c in C:
                    p1 = tuple(sorted((get_e(a1, b), get_e(a2, c))))
                    p2 = tuple(sorted((get_e(a1, c), get_e(a2, b))))
                    k211_blocks.append((a1, a2, b, c, p1, p2))

    zbasis = cycle_space_basis(V, edges)
    cycle_pairs_info = []
    for idx_i, zi in enumerate(zbasis):
        ei_list = [i for i in range(E) if (zi >> i) & 1]
        for idx_j in range(idx_i, len(zbasis)):
            zj = zbasis[idx_j]
            ej_list = [j for j in range(E) if (zj >> j) & 1]
            diag_par = 0
            adj_list = []
            indep_cnt = {}
            for i in ei_list:
                u1, v1 = edges[i]
                for j in ej_list:
                    if i == j:
                        diag_par ^= 1
                        continue
                    u2, v2 = edges[j]
                    if u1 == u2:
                        adj_list.append((u1, v1, v2))
                    elif u1 == v2:
                        adj_list.append((u1, v1, u2))
                    elif v1 == u2:
                        adj_list.append((v1, u1, v2))
                    elif v1 == v2:
                        adj_list.append((v1, u1, u2))
                    else:
                        p = (i, j) if i < j else (j, i)
                        indep_cnt[p] = indep_cnt.get(p, 0) ^ 1
            indep_list = [p for p, par in indep_cnt.items() if par]
            cycle_pairs_info.append((diag_par, adj_list, indep_list))

    pair_to_block = {}
    for bi, (p1, p2) in enumerate(c4_blocks):
        pair_to_block[p1] = (bi, 0)
        pair_to_block[p2] = (bi, 1)
    n_c4 = len(c4_blocks)
    for ki, (a1, a2, b, c, p1, p2) in enumerate(k211_blocks):
        pair_to_block[p1] = (n_c4 + ki, 0)
        pair_to_block[p2] = (n_c4 + ki, 1)

    cp_fast = []
    for diag_par, adj_list, indep_list in cycle_pairs_info:
        blist = [pair_to_block[p] for p in indep_list]
        cp_fast.append((diag_par, adj_list, blist))

    def check_rot_all_c4(rots):
        pos = [{u: idx for idx, u in enumerate(rots[v])} for v in range(V)]
        k211_active = []
        for a1, a2, b, c, _p1, _p2 in k211_blocks:
            pb = pos[b]
            pc = pos[c]
            cnt_b = int(pb[a1] < pb[a2]) + int(pb[a2] < pb[c]) + int(pb[c] < pb[a1])
            cnt_c = int(pc[a1] < pc[a2]) + int(pc[a2] < pc[b]) + int(pc[b] < pc[a1])
            k211_active.append(1 if (cnt_b == 2) == (cnt_c == 2) else 0)

        pre_eqs = []
        for diag_par, adj_list, blist in cp_fast:
            rhs = diag_par
            for sh, o1, o2 in adj_list:
                if pos[sh][o1] < pos[sh][o2]:
                    rhs ^= 1
            k_mask = 0
            c4_terms = []
            for bid, side in blist:
                if bid < n_c4:
                    c4_terms.append((bid, side))
                else:
                    ki = bid - n_c4
                    if k211_active[ki]:
                        k_mask ^= (1 << (n_c4 + ki))
                        rhs ^= side
            pre_eqs.append((rhs, k_mask, c4_terms))

        valid_bits = []
        for bits in itertools.product((0, 1), repeat=n_c4):
            eqs = {}
            ok = True
            for base_rhs, base_mask, c4_terms in pre_eqs:
                rhs = base_rhs
                mask = base_mask
                for bid, side in c4_terms:
                    if bits[bid]:
                        mask ^= (1 << bid)
                        rhs ^= side
                while mask:
                    hb = mask.bit_length() - 1
                    if hb in eqs:
                        pm, pr = eqs[hb]
                        mask ^= pm
                        rhs ^= pr
                    else:
                        eqs[hb] = (mask, rhs)
                        break
                else:
                    if rhs != 0:
                        ok = False
                        break
            if ok:
                valid_bits.append(bits)
        return valid_bits

    return c4_keys, check_rot_all_c4


def enumerate_m6_partition(part):
    cols = [0] * part[0] + [1] * part[1] + [2] * part[2]
    V = len(cols)
    c4_keys, check_rot_all_c4 = fast_admissible_checker(cols)

    rot_choices = []
    for v in range(V):
        nbrs = [u for u in range(V) if cols[u] != cols[v]]
        if len(nbrs) <= 1:
            rot_choices.append([tuple(nbrs)])
        else:
            first = nbrs[0]
            rest = nbrs[1:]
            rot_choices.append([(first,) + p for p in itertools.permutations(rest)])

    # Symmetry breaking on a single highest-degree vertex under color-preserving
    # permutations of the remaining vertices and global reflection.
    v_star = max(range(V), key=lambda v: len(rot_choices[v]))
    by_col = [[u for u in range(V) if cols[u] == c and u != v_star] for c in range(3)]
    orb_reps = []
    orb_seen = set()
    for r in rot_choices[v_star]:
        if r in orb_seen:
            continue
        orb_reps.append(r)
        for mir in (False, True):
            r0 = r[::-1] if mir else r
            for p0 in itertools.permutations(by_col[0]):
                for p1 in itertools.permutations(by_col[1]):
                    for p2 in itertools.permutations(by_col[2]):
                        mp = {}
                        for old, new in zip(by_col[0], p0):
                            mp[old] = new
                        for old, new in zip(by_col[1], p1):
                            mp[old] = new
                        for old, new in zip(by_col[2], p2):
                            mp[old] = new
                        rr = canon_rot(tuple(mp[u] for u in r0))
                        orb_seen.add(rr)
    rot_choices[v_star] = orb_reps

    seen = set()
    for rots in itertools.product(*rot_choices):
        valid_bits = check_rot_all_c4(rots)
        for bits in valid_bits:
            chi4_dict = dict(zip(c4_keys, bits))
            seen.add(canonical_form(cols, rots, chi4_dict))
    return seen


def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_dir = os.path.join(os.path.dirname(here), "certificates")
    atlas6_path = os.path.join(cert_dir, "atlas6.json")
    if not os.path.exists(atlas6_path):
        atlas6_path = os.path.join(here, "atlas6.json")

    parts = [(6, 0, 0), (5, 1, 0), (4, 2, 0), (4, 1, 1), (3, 3, 0), (3, 2, 1), (2, 2, 2)]
    enum_set = set()
    part_counts = {}
    for p in parts:
        s = enumerate_m6_partition(p)
        part_counts[p] = len(s)
        enum_set |= s

    require(len(enum_set) == 683, f"Expected 683 canonical m=6 flags, enumerated {len(enum_set)}")

    with open(atlas6_path, "r", encoding="utf-8") as f:
        atlas6 = json.load(f)
    classes = atlas6["classes"]
    require(len(classes) == 683, f"Expected 683 classes in atlas6.json, got {len(classes)}")

    atlas_set = set()
    for row in classes:
        cols = row["cols"]
        rots = tuple(tuple(r) for r in row["rots"])
        chi4_dict = {(a, b, c, d): val for a, b, c, d, val in row["chi4"]}
        rep = canonical_form(cols, rots, chi4_dict)
        require(rep not in atlas_set, f"Duplicate canonical class in atlas6.json at id={row['id']}")
        atlas_set.add(rep)

    require(
        enum_set == atlas_set,
        f"m=6 completeness mismatch: extra_enum={len(enum_set - atlas_set)}, extra_atlas={len(atlas_set - enum_set)}",
    )
    print(
        f"PASSED ({time.time() - t0:.2f}s): exhaustively enumerated 683/683 admissible m=6 classes "
        f"across all 7 partitions ({part_counts}) and matched atlas6.json 1-to-1."
    )


if __name__ == "__main__":
    main()
