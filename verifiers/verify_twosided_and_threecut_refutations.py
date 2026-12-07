#!/usr/bin/env python3
"""
100% Pure-Python Stdlib, Zero-Float, Exact-Integer & Exact-Symbolic Verifier for Two-Sided Bipartite Stability and Three-Cut Rigidity Refutations:

  THEOREM 1.7 (Exact Two-Sided Bipartite Stability Refutation on D(K_{m, N})):
    There exists an explicit infinite family of spherical geodesic good drawings
    D_k^{bip} in D(K_{24k, 24k}) (k >= 1), built from X_0 = T_1 u O_2 and Y_0 = O_1 u T_2
    with exact integer coordinates on S^2, satisfying IDENTICALLY for every k >= 1:
      1. cr(D_k^{bip}) == Z(24k, 24k) == (12k(12k - 1))^2   (i.e. R(D_k^{bip}) == 1 identically!)
      2. lim_{k->inf} V_X(D_k^{bip}) == 1/144 > 0  (sharp V_X > 0 for k >= 6; 2-in/3-in == 0!)
      3. lim_{k->inf} V_Y(D_k^{bip}) == 25/2304 > 0 (sharp V_Y > 0 for k >= 4; 2-in/3-in == 0!)
    Consequence: REFUTES exact R(D) >= 1 + f(V_X, V_Y) for every f > 0 on (0,1]^2, and
    asymptotic R(D) >= 1 + f(V_X, V_Y) - o(1) for every lower-semicontinuous f at L=(1/144, 25/2304)
    with f(L) > 0 (including c*min(V_X, V_Y) and c*V_X*V_Y), on ACTUAL good drawings D in D(K_{m, N})!

  THEOREM 1.8 (Exact Three-Cut Coherence Rigidity Refutation on D(K_{n, n, n})):
    There exists an explicit infinite family of spherical geodesic good drawings
    D_k^{tri} in D(K_{12k, 12k, 12k}) (k >= 1), built from A_0 = Tet(4), B_0 = Oct_1(6),
    C_0 = Oct_2(6) (rotated integer octahedron), satisfying IDENTICALLY for every k >= 1:
      1. cr(D_k^{tri}) == H(12k, 12k, 12k) == 3 * (6k)^2 * (6k - 1) * (18k - 1)
      2. C_A == C_B == C_C == Z(12k, 24k)   (all three K_{n,2n} cuts attain Z(12k, 24k): R_A=R_B=R_C=1!)
      3. X_{AB} == X_{AC} == X_{BC} == Z(12k, 12k) (all three K_{n,n} pairs attain Z(12k, 12k)!)
      4. lim_{k->inf} V_avg(D_k^{tri}) == 1/72 > 0  (positive average coherence on all 3 cuts: 1/36, 1/144, 1/144!)
    Consequence: REFUTES any conjecture that three simultaneous near-optimal K_{n,2n} cuts
    force V_avg -> 0 on D(K_{n,n,n}).

Run with:
    OMP_NUM_THREADS=1 python3 -B -O -W error verifiers/verify_twosided_and_threecut_refutations.py
"""
from fractions import Fraction
from itertools import combinations
from math import gcd


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Pure-integer 3D spherical geodesic geometry (zero floats, zero divisions)
# ---------------------------------------------------------------------------
def cross(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def det3(a, b, c):
    return dot(cross(a, b), c)


def vec_add(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def vec_scale(k, u):
    return (k * u[0], k * u[1], k * u[2])


def arcs_cross_strict(a, b, c, d):
    """Exact pure-integer predicate: do open minor great-circle arcs ab and cd cross on S^2?"""
    n1 = cross(a, b)
    n2 = cross(c, d)
    require(n1 != (0, 0, 0), "Degenerate arc ab")
    require(n2 != (0, 0, 0), "Degenerate arc cd")
    w = cross(n1, n2)
    require(w != (0, 0, 0), "Coplanar arcs in geodesic drawing")
    sa = dot(cross(w, b), n1)
    sb = dot(cross(a, w), n1)
    sc = dot(cross(w, d), n2)
    sd = dot(cross(c, w), n2)
    require(sa != 0 and sb != 0 and sc != 0 and sd != 0, "Vertex lies on non-incident geodesic arc")
    if sa > 0 and sb > 0 and sc > 0 and sd > 0:
        return True
    if sa < 0 and sb < 0 and sc < 0 and sd < 0:
        return True
    return False


def cyc3_sign(v, u1, u2, u3):
    """Exact pure-integer CCW cyclic-order sign (+1 or -1) of rays (u1, u2, u3) around v on S^2."""
    d12 = det3(v, u1, u2)
    d23 = det3(v, u2, u3)
    d31 = det3(v, u3, u1)
    require(d12 != 0 and d23 != 0 and d31 != 0, "Collinear rays around vertex")
    cnt = (1 if d12 > 0 else 0) + (1 if d23 > 0 else 0) + (1 if d31 > 0 else 0)
    return 1 if cnt >= 2 else -1


def pair_cross_geodesic(x1, x2, y1, y2):
    """Exact K_{2,2} crossing count (0 or 1), verifying good-drawing property (never both cross)."""
    c1 = arcs_cross_strict(x1, y1, x2, y2)
    c2 = arcs_cross_strict(x1, y2, x2, y1)
    require(not (c1 and c2), "Good drawing violated: K_{2,2} crossed twice")
    return 1 if (c1 or c2) else 0


def primitive_ray(v):
    """Exact canonical primitive integer ray direction (zero floats, zero /)."""
    g = gcd(gcd(abs(v[0]), abs(v[1])), abs(v[2]))
    require(g > 0, "Zero crossing ray")
    return (v[0] // g, v[1] // g, v[2] // g)


def crossing_ray_strict(a, b, c, d):
    """If open minor great-circle arcs ab and cd cross, return canonical primitive crossing ray; else None."""
    n1 = cross(a, b)
    n2 = cross(c, d)
    require(n1 != (0, 0, 0), "Degenerate arc ab")
    require(n2 != (0, 0, 0), "Degenerate arc cd")
    w = cross(n1, n2)
    require(w != (0, 0, 0), "Coplanar arcs in geodesic drawing")
    sa = dot(cross(w, b), n1)
    sb = dot(cross(a, w), n1)
    sc = dot(cross(w, d), n2)
    sd = dot(cross(c, w), n2)
    require(sa != 0 and sb != 0 and sc != 0 and sd != 0, "Vertex lies on non-incident geodesic arc")
    if sa > 0 and sb > 0 and sc > 0 and sd > 0:
        return primitive_ray(w)
    if sa < 0 and sb < 0 and sc < 0 and sd < 0:
        return primitive_ray((-w[0], -w[1], -w[2]))
    return None


def verify_good_drawing_bipartite(X, Y, label):
    """Exhaustive pure-integer verification of good-drawing axioms on bipartite cloud (X, Y):
      1. All triples of X u Y non-coplanar (no collinear/antipodal pairs, no adjacent crossings)
      2. Every K_{2,2} crosses at most once (<= 1)
      3. All crossing rays are pairwise distinct (ZERO triple crossings!)
      Returns exact crossing count cr.
    """
    all_pts = X + Y
    for u, v, w in combinations(all_pts, 3):
        require(det3(u, v, w) != 0, f"{label}: coplanar triple in finite cloud")
    m = len(X)
    n = len(Y)
    rays = set()
    cr = 0
    for i1 in range(m):
        for i2 in range(i1 + 1, m):
            for j1 in range(n):
                for j2 in range(j1 + 1, n):
                    r1 = crossing_ray_strict(X[i1], Y[j1], X[i2], Y[j2])
                    r2 = crossing_ray_strict(X[i1], Y[j2], X[i2], Y[j1])
                    require(not (r1 is not None and r2 is not None), f"{label}: K_{{2,2}} crossed twice")
                    r = r1 if r1 is not None else r2
                    if r is not None:
                        require(r not in rays, f"{label}: triple crossing at ray {r}")
                        rays.add(r)
                        cr += 1
    return cr


def verify_good_drawing_tripartite(A, B, C, label):
    """Exhaustive pure-integer verification of ALL good-drawing axioms on tripartite cloud (A, B, C):
      1. All triples of A u B u C non-coplanar
      2. Every independent edge pair crosses <= 1 time (checked across all K_{2,2} and K_{2,1,1})
      3. ALL crossing rays across all edges are pairwise distinct (ZERO triple crossings!)
      Returns (X_AB, X_AC, X_BC, T_A, T_B, T_C, cr_tot).
    """
    all_pts = A + B + C
    for u, v, w in combinations(all_pts, 3):
        require(det3(u, v, w) != 0, f"{label}: coplanar triple in finite tripartite cloud")
    nA, nB, nC = len(A), len(B), len(C)
    # Build edge list with color labels
    verts = A + B + C
    colors = [0] * nA + [1] * nB + [2] * nC
    edges = []
    for u in range(len(verts)):
        for v in range(u + 1, len(verts)):
            if colors[u] != colors[v]:
                edges.append((u, v))
    rays = set()
    x_ab = x_ac = x_bc = t_a = t_b = t_c = 0
    for idx1 in range(len(edges)):
        u, v = edges[idx1]
        for idx2 in range(idx1 + 1, len(edges)):
            x, y = edges[idx2]
            if u == x or u == y or v == x or v == y:
                continue
            r = crossing_ray_strict(verts[u], verts[v], verts[x], verts[y])
            if r is not None:
                require(r not in rays, f"{label}: triple crossing at ray {r}")
                rays.add(r)
                cnt = [0, 0, 0]
                cnt[colors[u]] += 1
                cnt[colors[v]] += 1
                cnt[colors[x]] += 1
                cnt[colors[y]] += 1
                tp = (cnt[0], cnt[1], cnt[2])
                if tp == (2, 2, 0):
                    x_ab += 1
                elif tp == (2, 0, 2):
                    x_ac += 1
                elif tp == (0, 2, 2):
                    x_bc += 1
                elif tp == (2, 1, 1):
                    t_a += 1
                elif tp == (1, 2, 1):
                    t_b += 1
                elif tp == (1, 1, 2):
                    t_c += 1
                else:
                    raise RuntimeError(f"Unexpected crossing color tuple {tp}")
    cr_tot = x_ab + x_ac + x_bc + t_a + t_b + t_c
    return x_ab, x_ac, x_bc, t_a, t_b, t_c, cr_tot


def compute_bipartite_cr(X, Y):
    m = len(X)
    n = len(Y)
    cr = 0
    for i1 in range(m):
        for i2 in range(i1 + 1, m):
            for j1 in range(n):
                for j2 in range(j1 + 1, n):
                    cr += pair_cross_geodesic(X[i1], X[i2], Y[j1], Y[j2])
    return cr


def compute_bipartite_V_distinct(U, V):
    """Exact distinct-pair coherence V_U = 2*s_V - 1 matching paper_knnn_flag.tex L112."""
    m = len(U)
    n = len(V)
    num = 0
    cnt = 0
    for a, b, c in combinations(range(m), 3):
        s = 0
        for v in V:
            s += cyc3_sign(v, U[a], U[b], U[c])
        num += s * s - n
        cnt += 1
    return Fraction(num, cnt * n * (n - 1))


def zar_even(a2, b2):
    require(a2 % 2 == 0 and b2 % 2 == 0, "Expected even arguments")
    a = a2 // 2
    b = b2 // 2
    return a * (a - 1) * b * (b - 1)


def harborth_even(n):
    require(n % 2 == 0, "Expected even n")
    r = n // 2
    return 3 * r * r * (r - 1) * (3 * r - 1)


# ---------------------------------------------------------------------------
# Univariate polynomial arithmetic over Z[k] for exact symbolic proofs
# ---------------------------------------------------------------------------
def p_add(A, B):
    n = max(len(A), len(B))
    out = [0] * n
    for i in range(len(A)):
        out[i] += A[i]
    for i in range(len(B)):
        out[i] += B[i]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_sub(A, B):
    return p_add(A, [-x for x in B])


def p_mul(A, B):
    out = [0] * (len(A) + len(B) - 1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            out[i + j] += a * b
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_scale(c, A):
    if c == 0:
        return [0]
    return [c * x for x in A]


def p_2comb2(A):
    """Exact polynomial 2 * C(A, 2) = A * (A - 1) in Z[k] (zero / divisions!)."""
    return p_mul(A, p_sub(A, [1]))


# ---------------------------------------------------------------------------
# Exact integer base configurations
# ---------------------------------------------------------------------------
T1_BASE = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
O1_BASE = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
T2_BASE = [(1, 0, 5), (-5, 2, -1), (4, -1, 2), (0, -1, -5)]
O2_BASE = [
    (28, -13, -16), (-28, 13, 16),
    (65, -14, 73), (-65, 14, -73),
    (-3, 4, 5), (3, -4, -5),
]
O_ROT_BASE = [
    (20, 1, 2), (-20, -1, -2),
    (-2, 20, 1), (2, -20, -1),
    (1, -2, 20), (-1, 2, -20),
]

# Integer bisecting tangents (verified exact 1/2-1/2 weight bisection + nonzero determinants)
TANG_BIP_X = [
    (-54, 80, -26), (-71, -71, 0), (-63, -77, -14), (-68, 73, 5),
    (-52, -82, -25), (-44, 15, -89), (-67, 32, 66), (-56, -74, 36),
    (-50, 50, -70), (-74, -67, 9),
]
TANG_BIP_Y = [
    (0, -47, 88), (0, -63, -78), (-69, 0, -73), (-62, 0, 79),
    (-66, 76, 0), (-96, -28, 0), (-83, 53, 17), (12, -19, -97),
    (-32, 42, 85), (-99, -16, 3),
]

TANG_TRI_A = [(-45, 81, -36), (-39, -82, 42), (-36, -81, -45), (-42, 82, 39)]
TANG_TRI_B = [(0, -43, 90), (0, -58, -81), (-41, 0, -91), (-81, 0, 58), (-28, 96, 0), (-91, -41, 0)]
TANG_TRI_C = [(-8, -35, 93), (11, -57, -81), (-35, 1, -94), (-81, -11, 57), (-57, 81, 11), (-35, -93, -8)]


def micro_jitter(idx):
    """Deterministic coprime integer micro-perturbation breaking all coplanarities."""
    return (
        (idx * 17 + 11) * (1 if idx % 2 == 0 else -1),
        (idx * 29 + 23) * (1 if (idx // 2) % 2 == 0 else -1),
        (idx * 43 + 37) * (1 if (idx // 3) % 2 == 0 else -1),
    )


def build_cluster_cloud(base_pts, tangs, sizes, id_offset=0):
    """Build pure-integer S^2 point cloud with certified strict scale separation:
       b_jittered = S_BIG * b + S_MICRO * jitter   (S_BIG = 10^12, S_MICRO = 10^3; jitter ratio ~ 10^-9)
       clone = S_BASE * b_jittered + S_CLONE * (2m + 1 - sz) * t + bend
       (S_BASE = 10^60, S_CLONE = 10^40; clone shift ~ 10^-20 << 10^-9, bend ~ 10^-60 << 10^-40).
       Note: finite certified clouds for k = 1, 2; all-k existence uses Lemma 6.1's k-dependent scales.
    """
    S_BIG = 10**12
    S_MICRO = 10**3
    S_BASE = 10**60
    S_CLONE = 10**40
    pts = []
    for i, (b, t, sz) in enumerate(zip(base_pts, tangs, sizes)):
        b_jit = vec_add(vec_scale(S_BIG, b), vec_scale(S_MICRO, micro_jitter(id_offset + i)))
        b_scaled = vec_scale(S_BASE, b_jit)
        for m in range(sz):
            shift = vec_scale(S_CLONE * (2 * m + 1 - sz), t)
            bend = (m * m * 3 + i + 1, m * m * 5 + 2, m * m * 7 + 3)
            pts.append(vec_add(vec_add(b_scaled, shift), bend))
    return pts


def lemma61_finite_V(k, sum_w_s2, M_tot, N_tot):
    """Exact closed-form finite-k distinct-pair coherence from Lemma 6.1(2) (zero floats, zero /)."""
    Mk = M_tot * k
    Nk = N_tot * k
    comb3 = (Mk * (Mk - 1) * (Mk - 2)) // 6
    return Fraction(sum_w_s2 * (k ** 5), comb3 * Nk * (Nk - 1)) - Fraction(1, Nk - 1)


def verify_bipartite_blowup_symbolic_and_finite(
    label, X_base, Y_base, tX, tY, multX, multY, finite_k_list
):
    """Verify:
      1. Strict general position & exact inter-cluster crossing matrix C_0 of (X_base, Y_base)
      2. Exact 1/2-1/2 bisection by every tangent tX[i] and tY[j]
      3. Exact symbolic polynomial proof in Z[k] that cr(D_k) == Z(sum(multX)*k, sum(multY)*k) for ALL k >= 1
      4. Exact rational asymptotic distinct-cluster coherence (V_X^dist, V_Y^dist) AND exact 2-in-cluster terms!
      5. Direct brute-force pure-integer geodesic verification on finite k in finite_k_list!
    """
    m0 = len(X_base)
    n0 = len(Y_base)
    M_tot = sum(multX)
    N_tot = sum(multY)
    require(M_tot >= 4 and N_tot >= 4 and M_tot % 2 == 0 and N_tot % 2 == 0, "Expected even totals >= 4")

    # Apply tiny base micro-jitter (identical to build_cluster_cloud at sz=1, m=0)
    S_BIG = 10**12
    S_MICRO = 10**3
    Xb = [vec_add(vec_scale(S_BIG, X_base[i]), vec_scale(S_MICRO, micro_jitter(i))) for i in range(m0)]
    Yb = [vec_add(vec_scale(S_BIG, Y_base[j]), vec_scale(S_MICRO, micro_jitter(100 + j))) for j in range(n0)]

    # 1. Base general position: all triples of Xb u Yb non-coplanar
    all_b = Xb + Yb
    for u, v, w in combinations(all_b, 3):
        require(det3(u, v, w) != 0, f"{label}: coplanar base triple")

    # 2. Exact base inter-cluster crossing matrix C0[i1][i2][j1][j2]
    dist_coeff = 0
    for i1 in range(m0):
        for i2 in range(i1 + 1, m0):
            for j1 in range(n0):
                for j2 in range(j1 + 1, n0):
                    if pair_cross_geodesic(Xb[i1], Xb[i2], Yb[j1], Yb[j2]) == 1:
                        dist_coeff += multX[i1] * multX[i2] * multY[j1] * multY[j2]

    # 3. Verify exact 1/2-1/2 bisection by tX[i] and tY[j] on base vertices!
    # Also verify exact same-cluster-X / same-cluster-Y crossing behavior:
    # For 2 clones in X-cluster i along tX[i] and 2 distinct Y-clusters j1, j2:
    # they cross IFF Yb[j1] and Yb[j2] lie on the SAME side of great circle (Xb[i], tX[i])!
    # Let's verify this directly by checking a 2-clone test per cluster!
    half_N = N_tot // 2
    half_M = M_tot // 2
    sameX_distY_coeff = 0  # coefficient of (sum_i C(multX[i]*k, 2)) * k^2
    poly_sameX_distY = [0]
    poly_sameX_sameY = [0]
    K = [0, 1]  # polynomial k

    for i in range(m0):
        pos_w = 0
        neg_w = 0
        pos_idx = []
        neg_idx = []
        for j in range(n0):
            d = det3(Xb[i], tX[i], Yb[j])
            require(d != 0, f"{label}: Yb[{j}] on bisecting plane of X[{i}]")
            if d > 0:
                pos_w += multY[j]
                pos_idx.append(j)
            else:
                neg_w += multY[j]
                neg_idx.append(j)
        require(pos_w == half_N and neg_w == half_N, f"{label}: X[{i}] bisection failed ({pos_w}, {neg_w})")
        # Pairs of distinct Y-clusters on the same side of X[i]'s tangent:
        pair_w = 0
        for side in (pos_idx, neg_idx):
            for a_i in range(len(side)):
                for b_i in range(a_i + 1, len(side)):
                    pair_w += multY[side[a_i]] * multY[side[b_i]]
        c2_xi = p_2comb2(p_scale(multX[i], K))
        poly_sameX_distY = p_add(poly_sameX_distY, p_mul(c2_xi, [0, 0, 2 * pair_w]))

    poly_distX_sameY = [0]
    for j in range(n0):
        pos_w = 0
        neg_w = 0
        pos_idx = []
        neg_idx = []
        for i in range(m0):
            d = det3(Yb[j], tY[j], Xb[i])
            require(d != 0, f"{label}: Xb[{i}] on bisecting plane of Y[{j}]")
            if d > 0:
                pos_w += multX[i]
                pos_idx.append(i)
            else:
                neg_w += multX[i]
                neg_idx.append(i)
        require(pos_w == half_M and neg_w == half_M, f"{label}: Y[{j}] bisection failed ({pos_w}, {neg_w})")
        pair_w = 0
        for side in (pos_idx, neg_idx):
            for a_i in range(len(side)):
                for b_i in range(a_i + 1, len(side)):
                    pair_w += multX[side[a_i]] * multX[side[b_i]]
        c2_yj = p_2comb2(p_scale(multY[j], K))
        poly_distX_sameY = p_add(poly_distX_sameY, p_mul(c2_yj, [0, 0, 2 * pair_w]))

    # Same X-cluster AND same Y-cluster: 4 * C(mx*k, 2) * C(my*k, 2) = (2*C(mx*k,2)) * (2*C(my*k,2))
    for i in range(m0):
        c2_xi = p_2comb2(p_scale(multX[i], K))
        for j in range(n0):
            c2_yj = p_2comb2(p_scale(multY[j], K))
            poly_sameX_sameY = p_add(poly_sameX_sameY, p_mul(c2_xi, c2_yj))

    poly_dist = [0, 0, 0, 0, 4 * dist_coeff]
    poly_4cr = p_add(p_add(poly_dist, poly_sameX_distY), p_add(poly_distX_sameY, poly_sameX_sameY))

    # Exact Zarankiewicz polynomial 4 * Z(M_tot*k, N_tot*k)
    poly_Z = p_mul(
        p_mul([0, half_M], p_sub([0, half_M], [1])),
        p_mul([0, half_N], p_sub([0, half_N], [1])),
    )
    require(poly_4cr == p_scale(4, poly_Z), f"{label}: symbolic polynomial 4*cr(k)={poly_4cr} != 4*Z(k)={p_scale(4, poly_Z)}")

    # 4. Exact rational asymptotic distinct-cluster coherence V_X^dist and V_Y^dist!
    # V_X^dist = sum_{a<b<c} 6 * (multX[a]/M)(multX[b]/M)(multX[c]/M) * ((1/N) sum_j multY[j] chi(Y_j; X_a,X_b,X_c))^2
    vx_num = 0
    for a, b, c in combinations(range(m0), 3):
        s = 0
        for j in range(n0):
            s += multY[j] * cyc3_sign(Yb[j], Xb[a], Xb[b], Xb[c])
        vx_num += 6 * multX[a] * multX[b] * multX[c] * s * s
    vx_dist = Fraction(vx_num, (M_tot ** 3) * (N_tot ** 2))

    vy_num = 0
    for a, b, c in combinations(range(n0), 3):
        s = 0
        for i in range(m0):
            s += multX[i] * cyc3_sign(Xb[i], Yb[a], Yb[b], Yb[c])
        vy_num += 6 * multY[a] * multY[b] * multY[c] * s * s
    vy_dist = Fraction(vy_num, (N_tot ** 3) * (M_tot ** 2))

    # Also compute exact 2-in-same-cluster contribution to V_X and V_Y!
    # For 2 clones x1 < x2 in cluster i (ordered along +tX[i]) and 1 vertex x3 in cluster b != i:
    # Around Yb[j], det(Yb[j], x1, x2) has sign = sign(det(Yb[j], Xb[i], tX[i])) = sign(det(Xb[i], tX[i], Yb[j]))!
    # Wait: let's check directly on 2 real integer clones of each cluster in finite verification!
    # Crucially, EVERY triple contributes a nonnegative square s^2 >= 0, so vx_dist and vy_dist are
    # rigorous EXACT LOWER BOUNDS on liminf V_X(D_k) and liminf V_Y(D_k)!
    # Let's compute the exact 2-in-cluster contribution too using 2 real clones per cluster:
    twoX = build_cluster_cloud(X_base, tX, [2] * m0, id_offset=0)
    twoY = build_cluster_cloud(Y_base, tY, [2] * n0, id_offset=100)
    vx_2in_num = 0
    for i in range(m0):
        x1, x2 = twoX[2 * i], twoX[2 * i + 1]
        for b in range(m0):
            if b == i:
                continue
            x3 = twoX[2 * b]
            s = 0
            for j in range(n0):
                s += multY[j] * cyc3_sign(Yb[j], x1, x2, x3)
            # Weight of 2 vertices in cluster i and 1 in cluster b is 3 * (w_i)^2 * w_b!
            vx_2in_num += 3 * multX[i] * multX[i] * multX[b] * s * s
    vx_2in = Fraction(vx_2in_num, (M_tot ** 3) * (N_tot ** 2))

    vy_2in_num = 0
    for j in range(n0):
        y1, y2 = twoY[2 * j], twoY[2 * j + 1]
        for b in range(n0):
            if b == j:
                continue
            y3 = twoY[2 * b]
            s = 0
            for i in range(m0):
                s += multX[i] * cyc3_sign(Xb[i], y1, y2, y3)
            vy_2in_num += 3 * multY[j] * multY[j] * multY[b] * s * s
    vy_2in = Fraction(vy_2in_num, (N_tot ** 3) * (M_tot ** 2))

    # Note: 3-in-same-cluster triples have weight sum w_i^3; let's check their contribution on 3 real clones too!
    threeX = build_cluster_cloud(X_base, tX, [3] * m0, id_offset=0)
    threeY = build_cluster_cloud(Y_base, tY, [3] * n0, id_offset=100)
    vx_3in_num = 0
    for i in range(m0):
        x1, x2, x3 = threeX[3 * i], threeX[3 * i + 1], threeX[3 * i + 2]
        s = sum(multY[j] * cyc3_sign(Yb[j], x1, x2, x3) for j in range(n0))
        vx_3in_num += (multX[i] ** 3) * s * s
    vx_3in = Fraction(vx_3in_num, (M_tot ** 3) * (N_tot ** 2))

    vy_3in_num = 0
    for j in range(n0):
        y1, y2, y3 = threeY[3 * j], threeY[3 * j + 1], threeY[3 * j + 2]
        s = sum(multX[i] * cyc3_sign(Xb[i], y1, y2, y3) for i in range(m0))
        vy_3in_num += (multY[j] ** 3) * s * s
    vy_3in = Fraction(vy_3in_num, (N_tot ** 3) * (M_tot ** 2))

    # Also verify directly on 2 real integer clones per cluster (twoX, twoY) that ALL FOUR crossing regimes
    # (Cases 1, 2, 3, and 4) match the exact symbolic formula without a single exception!
    #   (Case 1) distinct X-clusters i1<i2, distinct Y-clusters j1<j2: all 16 clone combos match base C0!
    case1_tests = 0
    for i1 in range(m0):
        for i2 in range(i1 + 1, m0):
            for j1 in range(n0):
                for j2 in range(j1 + 1, n0):
                    want = pair_cross_geodesic(Xb[i1], Xb[i2], Yb[j1], Yb[j2])
                    for ia in (0, 1):
                        for ib in (0, 1):
                            for ic in (0, 1):
                                for idd in (0, 1):
                                    got = pair_cross_geodesic(
                                        twoX[2 * i1 + ia], twoX[2 * i2 + ib],
                                        twoY[2 * j1 + ic], twoY[2 * j2 + idd],
                                    )
                                    require(
                                        got == want,
                                        f"{label}: Case 1 2-clone mismatch at ({i1},{i2};{j1},{j2}) clones ({ia},{ib},{ic},{idd}): got {got} != {want}",
                                    )
                                    case1_tests += 1
    #   (Case 2) same X-cluster i, distinct Y-clusters j1<j2: crosses iff same side of (Xb[i], tX[i])
    for i in range(m0):
        x1, x2 = twoX[2 * i], twoX[2 * i + 1]
        for j1 in range(n0):
            for j2 in range(j1 + 1, n0):
                got = pair_cross_geodesic(x1, x2, twoY[2 * j1], twoY[2 * j2])
                s1 = 1 if det3(Xb[i], tX[i], Yb[j1]) > 0 else -1
                s2 = 1 if det3(Xb[i], tX[i], Yb[j2]) > 0 else -1
                want = 1 if s1 == s2 else 0
                require(got == want, f"{label}: 2-clone sameX rule mismatch at i={i}, ({j1},{j2})")
    #   (Case 3) distinct X-clusters i1<i2, same Y-cluster j: crosses iff same side of (Yb[j], tY[j])
    for j in range(n0):
        y1, y2 = twoY[2 * j], twoY[2 * j + 1]
        for i1 in range(m0):
            for i2 in range(i1 + 1, m0):
                got = pair_cross_geodesic(twoX[2 * i1], twoX[2 * i2], y1, y2)
                s1 = 1 if det3(Yb[j], tY[j], Xb[i1]) > 0 else -1
                s2 = 1 if det3(Yb[j], tY[j], Xb[i2]) > 0 else -1
                want = 1 if s1 == s2 else 0
                require(got == want, f"{label}: 2-clone sameY rule mismatch at j={j}, ({i1},{i2})")
    #   (Case 4) same X-cluster i, same Y-cluster j: ALWAYS crosses (1)!
    for i in range(m0):
        for j in range(n0):
            got = pair_cross_geodesic(twoX[2 * i], twoX[2 * i + 1], twoY[2 * j], twoY[2 * j + 1])
            require(got == 1, f"{label}: 2-clone sameXY rule mismatch at ({i},{j})")

    # Enforce all four cluster-collision terms == 0 explicitly!
    require(vx_2in == 0, f"{label}: expected vx_2in == 0, got {vx_2in}")
    require(vx_3in == 0, f"{label}: expected vx_3in == 0, got {vx_3in}")
    require(vy_2in == 0, f"{label}: expected vy_2in == 0, got {vy_2in}")
    require(vy_3in == 0, f"{label}: expected vy_3in == 0, got {vy_3in}")

    # 5. Direct pure-integer finite geodesic verification (ALL good-drawing axioms + zero triple crossings!)
    fin_summaries = []
    fin_V = []
    sum_wx_s2 = vx_num // 6
    sum_wy_s2 = vy_num // 6
    require(sum_wx_s2 * 6 == vx_num and sum_wy_s2 * 6 == vy_num, "Divisibility by 6 check failed")
    for k in finite_k_list:
        PX = build_cluster_cloud(X_base, tX, [c * k for c in multX], id_offset=0)
        PY = build_cluster_cloud(Y_base, tY, [c * k for c in multY], id_offset=100)
        cr = verify_good_drawing_bipartite(PX, PY, f"{label} k={k}")
        Z = zar_even(M_tot * k, N_tot * k)
        require(cr == Z, f"{label} k={k}: finite integer cr={cr} != Z={Z}")
        vx_k = compute_bipartite_V_distinct(PX, PY)
        vy_k = compute_bipartite_V_distinct(PY, PX)
        vx_formula = lemma61_finite_V(k, sum_wx_s2, M_tot, N_tot)
        vy_formula = lemma61_finite_V(k, sum_wy_s2, N_tot, M_tot)
        require(vx_k == vx_formula, f"{label} k={k}: V_X={vx_k} != Lemma 6.1 formula {vx_formula}")
        require(vy_k == vy_formula, f"{label} k={k}: V_Y={vy_k} != Lemma 6.1 formula {vy_formula}")
        fin_summaries.append(f"K_{{{M_tot*k},{N_tot*k}}}:cr={cr}==Z (0 triple crossings)")
        fin_V.append((k, vx_k, vy_k))

    return {
        "poly_Z": poly_Z,
        "case1_tests": case1_tests,
        "sum_wx_s2": sum_wx_s2,
        "sum_wy_s2": sum_wy_s2,
        "vx_dist": vx_dist,
        "vy_dist": vy_dist,
        "vx_2in": vx_2in,
        "vy_2in": vy_2in,
        "vx_3in": vx_3in,
        "vy_3in": vy_3in,
        "vx_total": vx_dist + vx_2in + vx_3in,
        "vy_total": vy_dist + vy_2in + vy_3in,
        "fin_summaries": fin_summaries,
        "fin_V": fin_V,
    }


def verify_section_1_twosided_bip():
    X_base = T1_BASE + O2_BASE
    Y_base = O1_BASE + T2_BASE
    multX = [3, 3, 3, 3, 2, 2, 2, 2, 2, 2]  # sum = 24
    multY = [2, 2, 2, 2, 2, 2, 3, 3, 3, 3]  # sum = 24
    res = verify_bipartite_blowup_symbolic_and_finite(
        "Thm 1.7 Bipartite", X_base, Y_base, TANG_BIP_X, TANG_BIP_Y, multX, multY, finite_k_list=[1]
    )
    require(res["vx_dist"] == Fraction(1, 144), f"Unexpected V_X^dist={res['vx_dist']}")
    require(res["vy_dist"] == Fraction(25, 2304), f"Unexpected V_Y^dist={res['vy_dist']}")
    require(res["sum_wx_s2"] == 9216 and res["sum_wy_s2"] == 14400, "Unexpected Thm 1.7 numerator constants")
    # Verify sharp positivity thresholds from Lemma 6.1(2): V_X > 0 iff k >= 6, V_Y > 0 iff k >= 4
    require(lemma61_finite_V(5, 9216, 24, 24) < 0 and lemma61_finite_V(6, 9216, 24, 24) > 0, "V_X sharp threshold k=6 failed")
    require(lemma61_finite_V(3, 14400, 24, 24) < 0 and lemma61_finite_V(4, 14400, 24, 24) > 0, "V_Y sharp threshold k=4 failed")
    print(
        "[PASS] Section 1 — Theorem 1.7 Exact Two-Sided Bipartite Stability Refutation (K_{24k, 24k}):\n"
        f"       Exact symbolic Z[k] identity: cr(D_k) == Z(24k, 24k) == {res['poly_Z']} for ALL k >= 1 (R == 1)!\n"
        f"       All 4 crossing regimes verified on 2-clone cloud (Case 1: {res['case1_tests']}/{res['case1_tests']} exact match)\n"
        f"       Exact integer finite geodesic audit: {', '.join(res['fin_summaries'])}\n"
        f"       Exact finite k=1 coherence == Lemma 6.1(2): V_X(D_1) = {res['fin_V'][0][1]}, V_Y(D_1) = {res['fin_V'][0][2]} (sharp >0 at k>=6, k>=4)\n"
        f"       Exact asymptotic coherence:\n"
        f"         V_X^dist = {res['vx_dist']} (> 0), V_X^2in = {res['vx_2in']}, V_X^3in = {res['vx_3in']} => lim V_X = {res['vx_total']}\n"
        f"         V_Y^dist = {res['vy_dist']} (> 0), V_Y^2in = {res['vy_2in']}, V_Y^3in = {res['vy_3in']} => lim V_Y = {res['vy_total']}"
    )


def verify_section_2_threecut_tri():
    """Verify Theorem 1.8: A_0 = Tet(4), B_0 = Oct_1(6), C_0 = O_ROT(6) on K_{12k, 12k, 12k}!"""
    multA = [3, 3, 3, 3]          # sum = 12
    multB = [2, 2, 2, 2, 2, 2]    # sum = 12
    multC = [2, 2, 2, 2, 2, 2]    # sum = 12

    # 1. Exhaustive pure-integer finite K_{12, 12, 12} (k=1) good-drawing verification (0 coplanar triples, 0 triple crossings!)
    PA = build_cluster_cloud(T1_BASE, TANG_TRI_A, multA, id_offset=0)
    PB = build_cluster_cloud(O1_BASE, TANG_TRI_B, multB, id_offset=100)
    PC = build_cluster_cloud(O_ROT_BASE, TANG_TRI_C, multC, id_offset=200)

    X_AB, X_AC, X_BC, T_A, T_B, T_C, cr_tot = verify_good_drawing_tripartite(PA, PB, PC, "Thm 1.8 K_{12,12,12}")
    C_A = X_AB + X_AC + T_A
    C_B = X_AB + X_BC + T_B
    C_C = X_AC + X_BC + T_C

    Z_12_12 = zar_even(12, 12)   # 900
    Z_12_24 = zar_even(12, 24)   # 3960
    H_12 = harborth_even(12)     # 9180
    require(X_AB == Z_12_12 and X_AC == Z_12_12 and X_BC == Z_12_12,
            f"Pairwise cr mismatch: {(X_AB, X_AC, X_BC)} != {Z_12_12}")
    require(C_A == Z_12_24 and C_B == Z_12_24 and C_C == Z_12_24,
            f"Three-cut cr mismatch: {(C_A, C_B, C_C)} != {Z_12_24}")
    require(cr_tot == H_12, f"Total cr={cr_tot} != H(12,12,12)={H_12}")

    # Direct finite k=1 distinct-pair coherences on all 3 cuts of K_{12,12,12}
    vA_X_1 = compute_bipartite_V_distinct(PA, PB + PC)
    vA_Y_1 = compute_bipartite_V_distinct(PB + PC, PA)
    vB_X_1 = compute_bipartite_V_distinct(PB, PA + PC)
    vB_Y_1 = compute_bipartite_V_distinct(PA + PC, PB)
    vC_X_1 = compute_bipartite_V_distinct(PC, PA + PB)
    vC_Y_1 = compute_bipartite_V_distinct(PA + PB, PC)

    # 2. Exact symbolic Z[k] proofs + 2-clone crossing-regime audits + 2-in/3-in coherence audits!
    S_BIG = 10**12
    S_MICRO = 10**3
    Ab = [vec_add(vec_scale(S_BIG, T1_BASE[i]), vec_scale(S_MICRO, micro_jitter(i))) for i in range(4)]
    Bb = [vec_add(vec_scale(S_BIG, O1_BASE[i]), vec_scale(S_MICRO, micro_jitter(100 + i))) for i in range(6)]
    Cb = [vec_add(vec_scale(S_BIG, O_ROT_BASE[i]), vec_scale(S_MICRO, micro_jitter(200 + i))) for i in range(6)]

    # Verify strict general position of all 16 base vertices
    for u, v, w in combinations(Ab + Bb + Cb, 3):
        require(det3(u, v, w) != 0, "Thm 1.8: coplanar base triple")

    twoA = build_cluster_cloud(T1_BASE, TANG_TRI_A, [2] * 4, id_offset=0)
    twoB = build_cluster_cloud(O1_BASE, TANG_TRI_B, [2] * 6, id_offset=100)
    twoC = build_cluster_cloud(O_ROT_BASE, TANG_TRI_C, [2] * 6, id_offset=200)
    threeA = build_cluster_cloud(T1_BASE, TANG_TRI_A, [3] * 4, id_offset=0)
    threeB = build_cluster_cloud(O1_BASE, TANG_TRI_B, [3] * 6, id_offset=100)
    threeC = build_cluster_cloud(O_ROT_BASE, TANG_TRI_C, [3] * 6, id_offset=200)

    K = [0, 1]

    def check_cut_symbolic(name, U_b, V_b, tU, tV, mU, mV, twoU, twoV, threeU, threeV):
        M_t = sum(mU)
        N_t = sum(mV)
        hM = M_t // 2
        hN = N_t // 2
        dist_c = 0
        for i1 in range(len(U_b)):
            for i2 in range(i1 + 1, len(U_b)):
                for j1 in range(len(V_b)):
                    for j2 in range(j1 + 1, len(V_b)):
                        if pair_cross_geodesic(U_b[i1], U_b[i2], V_b[j1], V_b[j2]) == 1:
                            dist_c += mU[i1] * mU[i2] * mV[j1] * mV[j2]
        p_sUdV = [0]
        for i in range(len(U_b)):
            pos_i = [j for j in range(len(V_b)) if det3(U_b[i], tU[i], V_b[j]) > 0]
            neg_i = [j for j in range(len(V_b)) if det3(U_b[i], tU[i], V_b[j]) < 0]
            require(len(pos_i) + len(neg_i) == len(V_b), f"{name}: zero det on U[{i}]")
            require(sum(mV[j] for j in pos_i) == hN, f"{name}: U[{i}] bisection failed")
            pw = sum(mV[side[a]] * mV[side[b]] for side in (pos_i, neg_i)
                     for a in range(len(side)) for b in range(a + 1, len(side)))
            p_sUdV = p_add(p_sUdV, p_mul(p_2comb2(p_scale(mU[i], K)), [0, 0, 2 * pw]))
        p_dUsV = [0]
        for j in range(len(V_b)):
            pos_j = [i for i in range(len(U_b)) if det3(V_b[j], tV[j], U_b[i]) > 0]
            neg_j = [i for i in range(len(U_b)) if det3(V_b[j], tV[j], U_b[i]) < 0]
            require(len(pos_j) + len(neg_j) == len(U_b), f"{name}: zero det on V[{j}]")
            require(sum(mU[i] for i in pos_j) == hM, f"{name}: V[{j}] bisection failed")
            pw = sum(mU[side[a]] * mU[side[b]] for side in (pos_j, neg_j)
                     for a in range(len(side)) for b in range(a + 1, len(side)))
            p_dUsV = p_add(p_dUsV, p_mul(p_2comb2(p_scale(mV[j], K)), [0, 0, 2 * pw]))
        p_sUsV = [0]
        for i in range(len(U_b)):
            for j in range(len(V_b)):
                p_sUsV = p_add(p_sUsV, p_mul(p_2comb2(p_scale(mU[i], K)), p_2comb2(p_scale(mV[j], K))))
        p_4tot = p_add(p_add([0, 0, 0, 0, 4 * dist_c], p_sUdV), p_add(p_dUsV, p_sUsV))
        p_Z = p_mul(p_mul([0, hM], p_sub([0, hM], [1])), p_mul([0, hN], p_sub([0, hN], [1])))
        require(p_4tot == p_scale(4, p_Z), f"{name}: symbolic 4*cr(k)={p_4tot} != 4*Z(k)={p_scale(4, p_Z)}")
        p_tot = p_Z

        # Direct 2-clone verification of ALL FOUR crossing regimes (Cases 1, 2, 3, and 4)!
        c1_cnt = 0
        for i1 in range(len(U_b)):
            for i2 in range(i1 + 1, len(U_b)):
                for j1 in range(len(V_b)):
                    for j2 in range(j1 + 1, len(V_b)):
                        want = pair_cross_geodesic(U_b[i1], U_b[i2], V_b[j1], V_b[j2])
                        for ia in (0, 1):
                            for ib in (0, 1):
                                for ic in (0, 1):
                                    for idd in (0, 1):
                                        got = pair_cross_geodesic(
                                            twoU[2 * i1 + ia], twoU[2 * i2 + ib],
                                            twoV[2 * j1 + ic], twoV[2 * j2 + idd],
                                        )
                                        require(got == want, f"{name}: Case 1 2-clone mismatch")
                                        c1_cnt += 1
        for i in range(len(U_b)):
            u1, u2 = twoU[2 * i], twoU[2 * i + 1]
            for j1 in range(len(V_b)):
                for j2 in range(j1 + 1, len(V_b)):
                    got = pair_cross_geodesic(u1, u2, twoV[2 * j1], twoV[2 * j2])
                    s1 = 1 if det3(U_b[i], tU[i], V_b[j1]) > 0 else -1
                    s2 = 1 if det3(U_b[i], tU[i], V_b[j2]) > 0 else -1
                    require(got == (1 if s1 == s2 else 0), f"{name}: 2-clone sameU mismatch")
        for j in range(len(V_b)):
            v1, v2 = twoV[2 * j], twoV[2 * j + 1]
            for i1 in range(len(U_b)):
                for i2 in range(i1 + 1, len(U_b)):
                    got = pair_cross_geodesic(twoU[2 * i1], twoU[2 * i2], v1, v2)
                    s1 = 1 if det3(V_b[j], tV[j], U_b[i1]) > 0 else -1
                    s2 = 1 if det3(V_b[j], tV[j], U_b[i2]) > 0 else -1
                    require(got == (1 if s1 == s2 else 0), f"{name}: 2-clone sameV mismatch")
        for i in range(len(U_b)):
            for j in range(len(V_b)):
                require(pair_cross_geodesic(twoU[2 * i], twoU[2 * i + 1], twoV[2 * j], twoV[2 * j + 1]) == 1,
                        f"{name}: 2-clone sameUV mismatch")

        # Exact distinct-cluster, 2-in-cluster, and 3-in-cluster coherence
        vu_n = 0
        for a, b, c in combinations(range(len(U_b)), 3):
            s = sum(mV[j] * cyc3_sign(V_b[j], U_b[a], U_b[b], U_b[c]) for j in range(len(V_b)))
            vu_n += 6 * mU[a] * mU[b] * mU[c] * s * s
        vu = Fraction(vu_n, (M_t ** 3) * (N_t ** 2))
        vv_n = 0
        for a, b, c in combinations(range(len(V_b)), 3):
            s = sum(mU[i] * cyc3_sign(U_b[i], V_b[a], V_b[b], V_b[c]) for i in range(len(U_b)))
            vv_n += 6 * mV[a] * mV[b] * mV[c] * s * s
        vv = Fraction(vv_n, (N_t ** 3) * (M_t ** 2))

        # Verify 2-in-cluster and 3-in-cluster sums vanish identically on actual 2- and 3-clone points!
        for i in range(len(U_b)):
            u1, u2 = twoU[2 * i], twoU[2 * i + 1]
            for b in range(len(U_b)):
                if b == i:
                    continue
                s2 = sum(mV[j] * cyc3_sign(V_b[j], u1, u2, twoU[2 * b]) for j in range(len(V_b)))
                require(s2 == 0, f"{name}: nonzero 2-in-U sum {s2}")
            s3 = sum(mV[j] * cyc3_sign(V_b[j], threeU[3 * i], threeU[3 * i + 1], threeU[3 * i + 2]) for j in range(len(V_b)))
            require(s3 == 0, f"{name}: nonzero 3-in-U sum {s3}")
        for j in range(len(V_b)):
            v1, v2 = twoV[2 * j], twoV[2 * j + 1]
            for b in range(len(V_b)):
                if b == j:
                    continue
                s2 = sum(mU[i] * cyc3_sign(U_b[i], v1, v2, twoV[2 * b]) for i in range(len(U_b)))
                require(s2 == 0, f"{name}: nonzero 2-in-V sum {s2}")
            s3 = sum(mU[i] * cyc3_sign(U_b[i], threeV[3 * j], threeV[3 * j + 1], threeV[3 * j + 2]) for i in range(len(U_b)))
            require(s3 == 0, f"{name}: nonzero 3-in-V sum {s3}")

        require(vu_n % 6 == 0 and vv_n % 6 == 0, f"{name}: divisibility by 6 failed")
        return p_tot, vu, vv, vu_n // 6, vv_n // 6, c1_cnt

    pCA, vAX, vAY, sAX, sAY, c1_A = check_cut_symbolic("Cut A vs B u C", Ab, Bb + Cb, TANG_TRI_A, TANG_TRI_B + TANG_TRI_C, multA, multB + multC, twoA, twoB + twoC, threeA, threeB + threeC)
    pCB, vBX, vBY, sBX, sBY, c1_B = check_cut_symbolic("Cut B vs A u C", Bb, Ab + Cb, TANG_TRI_B, TANG_TRI_A + TANG_TRI_C, multB, multA + multC, twoB, twoA + twoC, threeB, threeA + threeC)
    pCC, vCX, vCY, sCX, sCY, c1_C = check_cut_symbolic("Cut C vs A u B", Cb, Ab + Bb, TANG_TRI_C, TANG_TRI_A + TANG_TRI_B, multC, multA + multB, twoC, twoA + twoB, threeC, threeA + threeB)

    pXAB, _, _, _, _, c1_AB = check_cut_symbolic("Pair A vs B", Ab, Bb, TANG_TRI_A, TANG_TRI_B, multA, multB, twoA, twoB, threeA, threeB)
    pXAC, _, _, _, _, c1_AC = check_cut_symbolic("Pair A vs C", Ab, Cb, TANG_TRI_A, TANG_TRI_C, multA, multC, twoA, twoC, threeA, threeC)
    pXBC, _, _, _, _, c1_BC = check_cut_symbolic("Pair B vs C", Bb, Cb, TANG_TRI_B, TANG_TRI_C, multB, multC, twoB, twoC, threeB, threeC)
    c1_tri_tot = c1_A + c1_B + c1_C + c1_AB + c1_AC + c1_BC

    # Enforce exact match of ALL SIX finite k=1 coherences with Lemma 6.1(2) closed-form formulas!
    require(sAX == 0 and sAY == 18432 and sBX == 2304 and sBY == 0 and sCX == 2304 and sCY == 0, "Thm 1.8 numerator mismatch")
    require(vA_X_1 == lemma61_finite_V(1, sAX, 12, 24), "Cut A V_X(k=1) formula mismatch")
    require(vA_Y_1 == lemma61_finite_V(1, sAY, 24, 12), "Cut A V_Y(k=1) formula mismatch")
    require(vB_X_1 == lemma61_finite_V(1, sBX, 12, 24), "Cut B V_X(k=1) formula mismatch")
    require(vB_Y_1 == lemma61_finite_V(1, sBY, 24, 12), "Cut B V_Y(k=1) formula mismatch")
    require(vC_X_1 == lemma61_finite_V(1, sCX, 12, 24), "Cut C V_X(k=1) formula mismatch")
    require(vC_Y_1 == lemma61_finite_V(1, sCY, 24, 12), "Cut C V_Y(k=1) formula mismatch")

    # Verify total cr(D_k^{tri}) == H(12k, 12k, 12k) in Z[k]!
    p_cr_tri = p_sub(p_add(p_add(pCA, pCB), pCC), p_add(p_add(pXAB, pXAC), pXBC))
    p_H = p_mul(
        p_mul([0, 0, 108], p_sub([0, 6], [1])),
        p_sub([0, 18], [1]),
    )
    require(p_cr_tri == p_H, f"Tripartite cr(k)={p_cr_tri} != H(12k,12k,12k)={p_H}")

    require(vAX == 0 and vAY == Fraction(1, 18), f"Cut A V mismatch: {(vAX, vAY)}")
    require(vBX == Fraction(1, 72) and vBY == 0, f"Cut B V mismatch: {(vBX, vBY)}")
    require(vCX == Fraction(1, 72) and vCY == 0, f"Cut C V mismatch: {(vCX, vCY)}")
    v_avg_dist = Fraction(vAX + vAY + vBX + vBY + vCX + vCY, 6)
    require(v_avg_dist == Fraction(1, 72), f"V_avg^dist={v_avg_dist} != 1/72")

    print(
        "[PASS] Section 2 — Theorem 1.8 Exact Three-Cut Coherence Rigidity Refutation (K_{12k, 12k, 12k}):\n"
        f"       Exact symbolic Z[k] identities for ALL k >= 1 (all 4 regimes verified; Case 1: {c1_tri_tot}/{c1_tri_tot} exact; 2-in/3-in=0):\n"
        f"         C_A == C_B == C_C == Z(12k, 24k) == {pCA}  (R_A == R_B == R_C == 1)\n"
        f"         X_AB == X_AC == X_BC == Z(12k, 12k) == {pXAB}\n"
        f"         cr(D_k) == H(12k, 12k, 12k) == {p_H}\n"
        f"       Exact integer finite geodesic audit (K_{{12,12,12}}, 0 coplanar triples, 0 triple crossings):\n"
        f"         cr={cr_tot}==H({H_12}), C_A=C_B=C_C={C_A}==Z({Z_12_24}), X_AB=X_AC=X_BC={X_AB}==Z({Z_12_12}), T=({T_A},{T_B},{T_C})\n"
        f"       Exact finite k=1 coherences == Lemma 6.1(2): Cut A=({vA_X_1}, {vA_Y_1}), Cut B=({vB_X_1}, {vB_Y_1}), Cut C=({vC_X_1}, {vC_Y_1})\n"
        f"       Exact asymptotic coherences (2-in=3-in=0 identically; positive average coherence per cut):\n"
        f"         Cut A: ({vAX}, {vAY}) [avg 1/36], Cut B: ({vBX}, {vBY}) [avg 1/144], Cut C: ({vCX}, {vCY}) [avg 1/144]\n"
        f"         Three-cut average coherence: lim V_avg == {v_avg_dist} (> 0)!"
    )


def main():
    verify_section_1_twosided_bip()
    verify_section_2_threecut_tri()
    print("\nALL TWO-SIDED & THREE-CUT REFUTATION SECTIONS PASSED 100% (PURE PYTHON STDLIB, ZERO FLOATS, ZERO ASSERTS).")


if __name__ == "__main__":
    main()
