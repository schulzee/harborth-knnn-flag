"""Standalone, pickle-free exhaustive Heffter-Edmonds spherical realizability verifier
for all 41 excluded m=6 classes in excluded6.json (relative to atlas6.json).
Zero HT shortcut, zero search-budget cutoff; also runs two positive controls.
"""
import os
import json
import time
import itertools


def edges_of(cols):
    V = len(cols)
    return [(u, v) for u in range(V) for v in range(u + 1, V) if cols[u] != cols[v]]


def check_planarization_exhaustive(V, edges, rots, crossing_pairs):
    X = len(crossing_pairs)
    E = len(edges)
    if E == 0:
        return True
    adj = [[] for _ in range(V)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    n_iso = sum(1 for v in range(V) if not adj[v])
    parent = list(range(V + X))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    for u, v in edges:
        union(u, v)
    for ci, (e1, e2) in enumerate(crossing_pairs):
        union(V + ci, edges[e1][0]); union(V + ci, edges[e2][0])
    C_comp = len(set(find(v) for v in range(V) if adj[v]))
    Vp_noniso = (V - n_iso) + X
    Ep = E + 2 * X
    target_F = 2 * C_comp - Vp_noniso + Ep

    edge_cross = [[] for _ in range(E)]
    for ci, (e1, e2) in enumerate(crossing_pairs):
        edge_cross[e1].append(ci); edge_cross[e2].append(ci)
    edge_perms = [list(itertools.permutations(lst)) for lst in edge_cross]
    e_of = {}
    for ei, (u, v) in enumerate(edges):
        e_of[(u, v)] = ei; e_of[(v, u)] = ei
    v_edge_order = [[e_of[(v, u)] for u in rots[v]] for v in range(V)]

    for ord_choice in itertools.product(*edge_perms):
        seg_id = 0; orig_out = {}
        cross_out = [[None, None, None, None] for _ in range(X)]
        for ei, (u, v) in enumerate(edges):
            seq = ord_choice[ei]
            nodes = [u] + [V + c for c in seq] + [v]
            for j in range(len(nodes) - 1):
                h_ab = 2 * seg_id; h_ba = 2 * seg_id + 1; seg_id += 1
                if j == 0:
                    orig_out[(u, ei)] = h_ab
                else:
                    ci = seq[j - 1]
                    cross_out[ci][1 if crossing_pairs[ci][0] == ei else 3] = h_ab
                if j == len(nodes) - 2:
                    orig_out[(v, ei)] = h_ba
                else:
                    ci = seq[j]
                    cross_out[ci][0 if crossing_pairs[ci][0] == ei else 2] = h_ba
        nH = 2 * Ep
        next_rot_base = [0] * nH
        for v in range(V):
            hs = [orig_out[(v, ei)] for ei in v_edge_order[v]]
            d = len(hs)
            for j in range(d):
                next_rot_base[hs[j]] = hs[(j + 1) % d]
        for bits in range(1 << X):
            next_rot = next_rot_base[:]
            for ci in range(X):
                a, b, c, d = cross_out[ci]
                if (bits >> ci) & 1:
                    next_rot[a] = c; next_rot[c] = b; next_rot[b] = d; next_rot[d] = a
                else:
                    next_rot[a] = d; next_rot[d] = b; next_rot[b] = c; next_rot[c] = a
            vis = bytearray(nH); faces = 0
            for h in range(nH):
                if not vis[h]:
                    faces += 1; cur = h
                    while not vis[cur]:
                        vis[cur] = 1; cur = next_rot[cur ^ 1]
            if faces == target_F:
                return True
    return False


def is_realizable(row):
    cols = row["cols"]
    rots = row["rots"]
    chi4 = {(a, b, c, d): val for a, b, c, d, val in row["chi4"]}
    V = len(cols)
    edges = edges_of(cols)
    eidx = {e: i for i, e in enumerate(edges)}
    def get_e(u, v):
        return eidx[(u, v) if u < v else (v, u)]
    cross_blocks = []
    for cA, cB in itertools.combinations(range(3), 2):
        A = [v for v in range(V) if cols[v] == cA]
        B = [v for v in range(V) if cols[v] == cB]
        for a1, a2 in itertools.combinations(A, 2):
            for b1, b2 in itertools.combinations(B, 2):
                if chi4[(a1, a2, b1, b2)] == 1:
                    cross_blocks.append((tuple(sorted((get_e(a1, b1), get_e(a2, b2)))),
                                         tuple(sorted((get_e(a1, b2), get_e(a2, b1))))))
    for cA in range(3):
        cB, cC = [c for c in range(3) if c != cA]
        A = [v for v in range(V) if cols[v] == cA]
        B = [v for v in range(V) if cols[v] == cB]
        C = [v for v in range(V) if cols[v] == cC]
        for a1, a2 in itertools.combinations(A, 2):
            for b in B:
                for c in C:
                    rb = [a1 if x == a1 else (a2 if x == a2 else -1) for x in rots[b] if x in (a1, a2, c)]
                    rc = [a1 if x == a1 else (a2 if x == a2 else -1) for x in rots[c] if x in (a1, a2, b)]
                    ib = rb.index(a1); rb = rb[ib:] + rb[:ib]
                    ic = rc.index(a1); rc = rc[ic:] + rc[:ic]
                    if rb == rc:
                        cross_blocks.append((tuple(sorted((get_e(a1, b), get_e(a2, c)))),
                                             tuple(sorted((get_e(a1, c), get_e(a2, b))))))
    X = len(cross_blocks)
    for bits in range(1 << X):
        cpairs = [cross_blocks[bi][(bits >> bi) & 1] for bi in range(X)]
        if check_planarization_exhaustive(V, edges, rots, cpairs):
            return True
    return False


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert_dir = os.path.join(os.path.dirname(here), "certificates")
    atlas6_path = os.path.join(cert_dir, "atlas6.json")
    if not os.path.exists(atlas6_path):
        atlas6_path = os.path.join(here, "atlas6.json")
    excl6_path = os.path.join(cert_dir, "excluded6.json")
    if not os.path.exists(excl6_path):
        excl6_path = os.path.join(here, "excluded6.json")
    with open(atlas6_path, "r", encoding="utf-8") as f:
        classes = json.load(f)["classes"]
    with open(excl6_path, "r", encoding="utf-8") as f:
        excl_ids = json.load(f)["ids"]

    t0 = time.time()
    # Positive controls (known realizable classes 0 and 2)
    for cid in (0, 2):
        if not is_realizable(classes[cid]):
            raise RuntimeError(f"Positive control {cid} failed!")
    # Exhaustive check of all 41 excluded classes
    n_unreal = 0
    for fid in excl_ids:
        if is_realizable(classes[fid]):
            raise RuntimeError(f"Class {fid} unexpectedly realizable!")
        n_unreal += 1
    print(f"PASSED ({time.time()-t0:.2f}s): 2/2 positive controls realizable, {n_unreal}/{len(excl_ids)} excluded classes PROVED unrealizable on S^2.")


if __name__ == "__main__":
    main()
