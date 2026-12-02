/* Fast C enumerator for all admissible reduced m=7 topological flags of K_{n,n,n}.
 * Extends valid m=6 flags (excluding the 41 proved-unrealizable flags) by 1 vertex,
 * checks that ALL 6 induced 6-vertex subflags are valid m=6 flags AND checks full
 * 7-vertex Hanani-Tutte R(z,z') = 0 mod 2!
 * Also verifies consistency against m6_flags.txt (must recover exact 642 valid m=6 hashes).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef struct {
    int V;
    uint8_t cols[7];
    uint8_t deg[7];
    uint8_t rots[7][7];
    uint64_t chi4; /* bit indexed by 4-tuple id in [0..C(V,4)-1] */
} Flag;

typedef struct {
    uint8_t b[48]; /* compact canonical key: cols[7], deg[7], rots (packed), chi4 (5 bytes) */
} Key;

static int tuple4_id_6[6][6][6][6];
static int tuple4_id_7[7][7][7][7];

static void init_tuple4(void) {
    int id = 0;
    for (int a=0;a<6;a++) for (int b=a+1;b<6;b++) for (int c=b+1;c<6;c++) for (int d=c+1;d<6;d++)
        tuple4_id_6[a][b][c][d] = id++;
    id = 0;
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++)
        tuple4_id_7[a][b][c][d] = id++;
}

static inline int get_t4(int V, int a, int b, int c, int d) {
    int x[4] = {a, b, c, d};
    /* sort 4 ints */
    if (x[0]>x[1]) { int t=x[0];x[0]=x[1];x[1]=t; }
    if (x[2]>x[3]) { int t=x[2];x[2]=x[3];x[3]=t; }
    if (x[0]>x[2]) { int t=x[0];x[0]=x[2];x[2]=t; }
    if (x[1]>x[3]) { int t=x[1];x[1]=x[3];x[3]=t; }
    if (x[1]>x[2]) { int t=x[1];x[1]=x[2];x[2]=t; }
    return (V == 6) ? tuple4_id_6[x[0]][x[1]][x[2]][x[3]] : tuple4_id_7[x[0]][x[1]][x[2]][x[3]];
}

/* Precomputed permutations of 0..k-1 for k=0..6 */
static int perms[7][720][6];
static int nperms[7] = {1, 1, 2, 6, 24, 120, 720};

static void init_perms(void) {
    for (int k = 0; k <= 6; k++) {
        if (k == 0) continue;
        int p[6];
        for (int i = 0; i < k; i++) p[i] = i;
        int cnt = 0;
        while (1) {
            for (int i = 0; i < k; i++) perms[k][cnt][i] = p[i];
            cnt++;
            int i = k - 2;
            while (i >= 0 && p[i] > p[i+1]) i--;
            if (i < 0) break;
            int j = k - 1;
            while (p[j] < p[i]) j--;
            int t = p[i]; p[i] = p[j]; p[j] = t;
            for (int l = i+1, r = k-1; l < r; l++, r--) { t = p[l]; p[l] = p[r]; p[r] = t; }
        }
    }
}

static const int cperms[6][3] = {
    {0,1,2}, {0,2,1}, {1,0,2}, {1,2,0}, {2,0,1}, {2,1,0}
};

static Key canonical_key_ex(const Flag *F, int include_chi4) {
    int V = F->V;
    int cnt[3] = {0, 0, 0};
    int byc[3][7];
    for (int v = 0; v < V; v++) byc[F->cols[v]][cnt[F->cols[v]]++] = v;

    /* Target sorted color counts */
    int scnt[3] = {cnt[0], cnt[1], cnt[2]};
    if (scnt[0] < scnt[1]) { int t=scnt[0];scnt[0]=scnt[1];scnt[1]=t; }
    if (scnt[1] < scnt[2]) { int t=scnt[1];scnt[1]=scnt[2];scnt[2]=t; }
    if (scnt[0] < scnt[1]) { int t=scnt[0];scnt[0]=scnt[1];scnt[1]=t; }

    Key best;
    int has_best = 0;

    /* Pre-extract existing chi4 4-tuples for fast remapping */
    int c4_tups[35][4];
    int n_c4 = 0;
    if (include_chi4 && F->chi4) {
        for (int a=0;a<V;a++) for (int b=a+1;b<V;b++) for (int c=b+1;c<V;c++) for (int d=c+1;d<V;d++) {
            int tid = (V==6) ? tuple4_id_6[a][b][c][d] : tuple4_id_7[a][b][c][d];
            if ((F->chi4 >> tid) & 1ULL) {
                c4_tups[n_c4][0]=a; c4_tups[n_c4][1]=b; c4_tups[n_c4][2]=c; c4_tups[n_c4][3]=d;
                n_c4++;
            }
        }
    }

    for (int cpi = 0; cpi < 6; cpi++) {
        int oc0 = cperms[cpi][0], oc1 = cperms[cpi][1], oc2 = cperms[cpi][2];
        if (cnt[oc0] != scnt[0] || cnt[oc1] != scnt[1] || cnt[oc2] != scnt[2]) continue;
        int n0 = scnt[0], n1 = scnt[1], n2 = scnt[2];
        if (n0 > 6) {
            memset(&best, 0, sizeof(Key)); best.b[0] = (uint8_t)n0; return best;
        }

        for (int mir = 0; mir < 2; mir++) {
            for (int i0 = 0; i0 < nperms[n0]; i0++) {
                for (int i1 = 0; i1 < nperms[n1]; i1++) {
                    for (int i2 = 0; i2 < nperms[n2]; i2++) {
                        int perm[7], inv[7];
                        int pos = 0;
                        for (int k = 0; k < n0; k++) perm[pos++] = byc[oc0][perms[n0][i0][k]];
                        for (int k = 0; k < n1; k++) perm[pos++] = byc[oc1][perms[n1][i1][k]];
                        for (int k = 0; k < n2; k++) perm[pos++] = byc[oc2][perms[n2][i2][k]];
                        for (int k = 0; k < V; k++) inv[perm[k]] = k;

                        Key cand;
                        memset(&cand, 0, sizeof(Key));
                        int p = 0;
                        cand.b[p++] = (uint8_t)n0;
                        cand.b[p++] = (uint8_t)n1;
                        cand.b[p++] = (uint8_t)n2;
                        for (int nv = 0; nv < V; nv++) {
                            int ov = perm[nv];
                            int d = F->deg[ov];
                            if (d == 0) continue;
                            uint8_t tmp[7];
                            int minv = 99, mini = 0;
                            for (int j = 0; j < d; j++) {
                                int u = mir ? F->rots[ov][d - 1 - j] : F->rots[ov][j];
                                uint8_t nu = (uint8_t)inv[u];
                                tmp[j] = nu;
                                if (nu < minv) { minv = nu; mini = j; }
                            }
                            for (int j = 0; j < d; j++) {
                                cand.b[p++] = tmp[(mini + j) % d];
                            }
                        }
                        if (include_chi4) {
                            uint64_t nchi = 0;
                            for (int k = 0; k < n_c4; k++) {
                                int tid = get_t4(V, inv[c4_tups[k][0]], inv[c4_tups[k][1]], inv[c4_tups[k][2]], inv[c4_tups[k][3]]);
                                nchi |= (1ULL << tid);
                            }
                            for (int j = 0; j < 5; j++) cand.b[p++] = (uint8_t)((nchi >> (8 * j)) & 0xFF);
                        }

                        if (!has_best || memcmp(cand.b, best.b, 48) < 0) {
                            best = cand;
                            has_best = 1;
                        }
                    }
                }
            }
        }
    }
    return best;
}

static inline Key canonical_key(const Flag *F) { return canonical_key_ex(F, 1); }
static inline Key canonical_rot_key(const Flag *F) { return canonical_key_ex(F, 0); }

/* Open-addressed hash table for Keys */
typedef struct {
    Key *keys;
    uint8_t *used;
    size_t cap;
    size_t size;
} HashSet;

static uint64_t hash_key(const Key *k) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < 48; i++) {
        h ^= k->b[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static void hs_init(HashSet *hs, size_t cap) {
    hs->cap = cap;
    hs->size = 0;
    hs->keys = (Key *)calloc(cap, sizeof(Key));
    hs->used = (uint8_t *)calloc(cap, 1);
}

static int hs_contains(const HashSet *hs, const Key *k) {
    size_t mask = hs->cap - 1;
    size_t idx = (size_t)hash_key(k) & mask;
    while (hs->used[idx]) {
        if (memcmp(hs->keys[idx].b, k->b, 48) == 0) return 1;
        idx = (idx + 1) & mask;
    }
    return 0;
}

static int hs_insert(HashSet *hs, const Key *k) {
    size_t mask = hs->cap - 1;
    size_t idx = (size_t)hash_key(k) & mask;
    while (hs->used[idx]) {
        if (memcmp(hs->keys[idx].b, k->b, 48) == 0) return 0;
        idx = (idx + 1) & mask;
    }
    hs->used[idx] = 1;
    hs->keys[idx] = *k;
    hs->size++;
    return 1;
}

static void restrict_6(const Flag *F7, int del_v, Flag *F6) {
    F6->V = 6;
    int map[7];
    int nv = 0;
    for (int v = 0; v < 7; v++) {
        if (v == del_v) { map[v] = -1; continue; }
        map[v] = nv;
        F6->cols[nv] = F7->cols[v];
        nv++;
    }
    for (int v = 0; v < 7; v++) {
        if (v == del_v) continue;
        int rv = map[v];
        int nd = 0;
        for (int j = 0; j < F7->deg[v]; j++) {
            int u = F7->rots[v][j];
            if (u != del_v) F6->rots[rv][nd++] = (uint8_t)map[u];
        }
        F6->deg[rv] = (uint8_t)nd;
    }
    uint64_t nc = 0;
    for (int a=0;a<7;a++) if (a!=del_v)
    for (int b=a+1;b<7;b++) if (b!=del_v)
    for (int c=b+1;c<7;c++) if (c!=del_v)
    for (int d=c+1;d<7;d++) if (d!=del_v) {
        if ((F7->chi4 >> tuple4_id_7[a][b][c][d]) & 1ULL) {
            nc |= (1ULL << tuple4_id_6[map[a]][map[b]][map[c]][map[d]]);
        }
    }
    F6->chi4 = nc;
}

/* Full 7-vertex Hanani-Tutte checker: checks if there exists an assignment of which pair crosses
 * in every crossing C4 and crossing K211 such that R(z, z') = 0 mod 2 for all cycle basis pairs!
 */
static int check_ht_7(const Flag *F) {
    int V = 7;
    int eu[21], ev[21], E = 0;
    int eidx[7][7];
    memset(eidx, -1, sizeof(eidx));
    for (int u = 0; u < V; u++) for (int v = u+1; v < V; v++) {
        if (F->cols[u] != F->cols[v]) {
            eidx[u][v] = eidx[v][u] = E;
            eu[E] = u; ev[E] = v; E++;
        }
    }
    /* Build spanning forest and fundamental cycles */
    int vis[7] = {0}, par[7], pare[7];
    uint32_t zbasis[20];
    int nz = 0;
    for (int s = 0; s < V; s++) {
        if (vis[s]) continue;
        int q[7], qh = 0, qt = 0;
        q[qt++] = s; vis[s] = 1; par[s] = -1; pare[s] = -1;
        while (qh < qt) {
            int u = q[qh++];
            for (int v = 0; v < V; v++) {
                if (eidx[u][v] >= 0 && !vis[v]) {
                    vis[v] = 1; par[v] = u; pare[v] = eidx[u][v]; q[qt++] = v;
                }
            }
        }
    }
    int is_tree[21] = {0};
    for (int v = 0; v < V; v++) if (pare[v] >= 0) is_tree[pare[v]] = 1;
    for (int ei = 0; ei < E; ei++) {
        if (is_tree[ei]) continue;
        uint32_t cyc = (1U << ei);
        /* path from eu[ei] to root XOR path from ev[ei] to root */
        int cur = eu[ei];
        while (par[cur] >= 0) { cyc ^= (1U << pare[cur]); cur = par[cur]; }
        cur = ev[ei];
        while (par[cur] >= 0) { cyc ^= (1U << pare[cur]); cur = par[cur]; }
        zbasis[nz++] = cyc;
    }

    /* Rotation positions */
    int rot_pos[7][7];
    for (int v = 0; v < V; v++)
        for (int j = 0; j < F->deg[v]; j++)
            rot_pos[v][F->rots[v][j]] = j;

    /* Crossing blocks: C4 with chi4=1 and K211 with rot_b == rot_c */
    /* Map each unordered edge pair (e1 < e2) -> (block_id, choice 0/1) */
    int p2b[21][21];
    int p2ch[21][21];
    memset(p2b, -1, sizeof(p2b));
    int nblk = 0;
    for (int a=0;a<V;a++) for (int b=a+1;b<V;b++) for (int c=b+1;c<V;c++) for (int d=c+1;d<V;d++) {
        int vs[4] = {a,b,c,d};
        int cc[3] = {0,0,0};
        for (int k=0;k<4;k++) cc[F->cols[vs[k]]]++;
        int nzero = (cc[0]==0)+(cc[1]==0)+(cc[2]==0);
        if (nzero == 1 && (cc[0]==2 || cc[1]==2)) {
            /* C4 */
            if (!((F->chi4 >> tuple4_id_7[a][b][c][d]) & 1ULL)) continue;
            int g[2][2], gc[2] = {0,0};
            int c0 = (cc[0]==2)?0:1;
            for (int k=0;k<4;k++) {
                int idx = (F->cols[vs[k]]==c0)?0:1;
                g[idx][gc[idx]++] = vs[k];
            }
            int e1 = eidx[g[0][0]][g[1][0]], e2 = eidx[g[0][1]][g[1][1]];
            int f1 = eidx[g[0][0]][g[1][1]], f2 = eidx[g[0][1]][g[1][0]];
            if (e1 > e2) { int t=e1;e1=e2;e2=t; }
            if (f1 > f2) { int t=f1;f1=f2;f2=t; }
            p2b[e1][e2] = nblk; p2ch[e1][e2] = 0;
            p2b[f1][f2] = nblk; p2ch[f1][f2] = 1;
            nblk++;
        } else if (nzero == 0) {
            /* K211: one color has 2 vertices */
            int cA = (cc[0]==2)?0:((cc[1]==2)?1:2);
            int a1=-1, a2=-1, bb=-1, cc_v=-1;
            for (int k=0;k<4;k++) {
                if (F->cols[vs[k]] == cA) { if (a1<0) a1=vs[k]; else a2=vs[k]; }
                else { if (bb<0) bb=vs[k]; else cc_v=vs[k]; }
            }
            /* Check rot_bb(a1, a2, cc_v) == rot_cc_v(a1, a2, bb) */
            int pb1 = rot_pos[bb][a1], pb2 = rot_pos[bb][a2], pbc = rot_pos[bb][cc_v];
            int cyc_b = ((pb1 < pb2) + (pb2 < pbc) + (pbc < pb1)) == 2; /* 1 if (a1,a2,c) in cyclic order */
            int pc1 = rot_pos[cc_v][a1], pc2 = rot_pos[cc_v][a2], pcb = rot_pos[cc_v][bb];
            int cyc_c = ((pc1 < pc2) + (pc2 < pcb) + (pcb < pc1)) == 2;
            if (cyc_b == cyc_c) {
                int e1 = eidx[a1][bb], e2 = eidx[a2][cc_v];
                int f1 = eidx[a1][cc_v], f2 = eidx[a2][bb];
                if (e1 > e2) { int t=e1;e1=e2;e2=t; }
                if (f1 > f2) { int t=f1;f1=f2;f2=t; }
                p2b[e1][e2] = nblk; p2ch[e1][e2] = 0;
                p2b[f1][f2] = nblk; p2ch[f1][f2] = 1;
                nblk++;
            }
        }
    }

    /* Gaussian elimination over GF(2) on nblk <= 60 variables (bitmask in uint64_t!) */
    uint64_t piv[64];
    uint8_t prhs[64];
    memset(piv, 0, sizeof(piv));
    for (int zi = 0; zi < nz; zi++) {
        uint32_t m1 = zbasis[zi];
        for (int zj = zi; zj < nz; zj++) {
            uint32_t m2 = zbasis[zj];
            uint64_t mask = 0;
            uint8_t rhs = 0;
            for (int i = 0; i < E; i++) {
                if (!((m1 >> i) & 1U)) continue;
                int u1 = eu[i], v1 = ev[i];
                for (int j = 0; j < E; j++) {
                    if (!((m2 >> j) & 1U)) continue;
                    if (i == j) { rhs ^= 1; continue; }
                    int u2 = eu[j], v2 = ev[j];
                    if (u1 == u2) rhs ^= (rot_pos[u1][v1] < rot_pos[u1][v2]);
                    else if (u1 == v2) rhs ^= (rot_pos[u1][v1] < rot_pos[u1][u2]);
                    else if (v1 == u2) rhs ^= (rot_pos[v1][u1] < rot_pos[v1][v2]);
                    else if (v1 == v2) rhs ^= (rot_pos[v1][u1] < rot_pos[v1][u2]);
                    else {
                        int a = (i < j) ? i : j, b = (i < j) ? j : i;
                        if (p2b[a][b] >= 0) {
                            mask ^= (1ULL << p2b[a][b]);
                            if (p2ch[a][b] == 0) rhs ^= 1;
                        }
                    }
                }
            }
            while (mask) {
                int hb = 63 - __builtin_clzll(mask);
                if (piv[hb]) { mask ^= piv[hb]; rhs ^= prhs[hb]; }
                else { piv[hb] = mask; prhs[hb] = rhs; mask = 0; rhs = 0; break; }
            }
            if (rhs) return 0; /* inconsistent! */
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    init_tuple4();
    init_perms();
    int filter_bad = (argc > 1 && atoi(argv[1]) == 1) ? 1 : 0;
    const char *m6_path = (argc > 2) ? argv[2] : "m6_flags.txt";
    const char *out_path = (argc > 3) ? argv[3] : "flags_m7.bin";

    FILE *fp = fopen(m6_path, "r");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", m6_path); return 1; }
    int n6;
    fscanf(fp, "%d", &n6);
    Flag flags6[700];
    int bad6[700];
    HashSet valid6, valid6_rots;
    hs_init(&valid6, 4096);
    hs_init(&valid6_rots, 4096);

    for (int i = 0; i < n6; i++) {
        int idx, bad;
        fscanf(fp, "%d %d", &idx, &bad);
        bad6[i] = bad;
        Flag *F = &flags6[i];
        F->V = 6;
        for (int v = 0; v < 6; v++) { int c; fscanf(fp, "%d", &c); F->cols[v] = (uint8_t)c; }
        for (int v = 0; v < 6; v++) {
            int d; fscanf(fp, "%d", &d); F->deg[v] = (uint8_t)d;
            for (int j = 0; j < d; j++) { int u; fscanf(fp, "%d", &u); F->rots[v][j] = (uint8_t)u; }
        }
        int nc4; fscanf(fp, "%d", &nc4);
        F->chi4 = 0;
        for (int j = 0; j < nc4; j++) {
            int a1,a2,b1,b2,val;
            fscanf(fp, "%d %d %d %d %d", &a1,&a2,&b1,&b2,&val);
            if (val) F->chi4 |= (1ULL << get_t4(6, a1, a2, b1, b2));
        }
        if (!filter_bad || !bad) {
            Key k = canonical_key(F);
            hs_insert(&valid6, &k);
            Key kr = canonical_rot_key(F);
            hs_insert(&valid6_rots, &kr);
        }
    }
    fclose(fp);
    printf("Loaded %d m=6 flags (%d valid, %d rot_systems, filter_bad=%d)\n", n6, (int)valid6.size, (int)valid6_rots.size, filter_bad);
    fflush(stdout);

    FILE *fout = fopen(out_path, "wb");
    if (!fout) { fprintf(stderr, "Cannot open %s\n", out_path); return 1; }

    /* Extend each valid m=6 flag by ALL distinct new_col choices that give target partition!
     * Crucial: when parent has equal-sized color classes (like (3,3,0) or (2,2,2)), the classes
     * are NOT symmetric under Aut(F6), so we MUST try every class of that size!
     */
    const struct { int p0, p1, p2; int ncols; int cols[3]; } tasks[8] = {
        {6,0,0, 1, {0,0,0}},
        {5,1,0, 1, {0,0,0}},
        {4,2,0, 1, {0,0,0}},
        {4,1,1, 1, {0,0,0}},
        {3,3,0, 2, {0,1,0}},
        {3,2,1, 1, {0,0,0}},
        {3,2,1, 1, {1,0,0}},
        {2,2,2, 3, {0,1,2}}
    };

    size_t total_m7 = 0;
    for (int ti = 0; ti < 8; ti++) {
        clock_t t0 = clock();
        int p0 = tasks[ti].p0, p1 = tasks[ti].p1, p2 = tasks[ti].p2;
        HashSet seen7;
        hs_init(&seen7, 1 << 20); /* 1M slots */
        long long n_rot_ok = 0, n_sub6_ok = 0, n_ht_ok = 0;

        for (int ci = 0; ci < tasks[ti].ncols; ci++) {
            int new_col = tasks[ti].cols[ci];
            for (int fi = 0; fi < n6; fi++) {
                if (filter_bad && bad6[fi]) continue;
                const Flag *F6 = &flags6[fi];
                int cc[3] = {0,0,0};
                for (int v=0;v<6;v++) cc[F6->cols[v]]++;
                if (cc[0]!=p0 || cc[1]!=p1 || cc[2]!=p2) continue;

                int nbrs[6], nn = 0, same[6], ns = 0;
                for (int v=0;v<6;v++) {
                    if (F6->cols[v] != new_col) nbrs[nn++] = v;
                    else same[ns++] = v;
                }
                int new_c4_tid[12], n_new_c4 = 0;
                for (int si = 0; si < ns; si++) {
                    int us = same[si];
                    for (int cB = 0; cB < 3; cB++) {
                        if (cB == new_col) continue;
                        int B[6], nb = 0;
                        for (int v=0;v<6;v++) if (F6->cols[v]==cB) B[nb++] = v;
                        for (int i=0;i<nb;i++) for (int j=i+1;j<nb;j++)
                            new_c4_tid[n_new_c4++] = get_t4(7, us, 6, B[i], B[j]);
                    }
                }
                uint64_t base_chi4 = 0;
                for (int a=0;a<6;a++) for (int b=a+1;b<6;b++) for (int c=b+1;c<6;c++) for (int d=c+1;d<6;d++) {
                    if ((F6->chi4 >> tuple4_id_6[a][b][c][d]) & 1ULL)
                        base_chi4 |= (1ULL << tuple4_id_7[a][b][c][d]);
                }
                int ins_cnt[6], tot_ins = 1;
                for (int i = 0; i < nn; i++) {
                    int d = F6->deg[nbrs[i]];
                    ins_cnt[i] = (d <= 1) ? 1 : d;
                    tot_ins *= ins_cnt[i];
                }
                int nr6 = (nn <= 2) ? 1 : nperms[nn - 1];

                for (int ic = 0; ic < tot_ins; ic++) {
                    Flag F7;
                    F7.V = 7;
                    for (int v=0;v<6;v++) { F7.cols[v] = F6->cols[v]; F7.deg[v] = F6->deg[v]; memcpy(F7.rots[v], F6->rots[v], 7); }
                    F7.cols[6] = (uint8_t)new_col;
                    F7.deg[6] = (uint8_t)nn;

                    int tmp = ic;
                    for (int i = 0; i < nn; i++) {
                        int u = nbrs[i];
                        int pos = tmp % ins_cnt[i]; tmp /= ins_cnt[i];
                        int d = F6->deg[u];
                        if (d <= 1) {
                            F7.rots[u][d] = 6; F7.deg[u] = (uint8_t)(d + 1);
                        } else {
                            for (int j = 0; j < pos; j++) F7.rots[u][j] = F6->rots[u][j];
                            F7.rots[u][pos] = 6;
                            for (int j = pos; j < d; j++) F7.rots[u][j + 1] = F6->rots[u][j];
                            F7.deg[u] = (uint8_t)(d + 1);
                        }
                    }

                    for (int r6i = 0; r6i < nr6; r6i++) {
                        if (nn <= 2) {
                            for (int j = 0; j < nn; j++) F7.rots[6][j] = (uint8_t)nbrs[j];
                        } else {
                            F7.rots[6][0] = (uint8_t)nbrs[0];
                            for (int j = 0; j < nn - 1; j++) F7.rots[6][j + 1] = (uint8_t)nbrs[1 + perms[nn - 1][r6i][j]];
                        }

                        F7.chi4 = 0;
                        int ok_rot = 1;
                        for (int dv = 0; dv < 6; dv++) {
                            Flag sub6;
                            restrict_6(&F7, dv, &sub6);
                            Key kr = canonical_rot_key(&sub6);
                            if (!hs_contains(&valid6_rots, &kr)) { ok_rot = 0; break; }
                        }
                        if (!ok_rot) continue;
                        n_rot_ok++;

                        int nmask = 1 << n_new_c4;
                        for (int bm = 0; bm < nmask; bm++) {
                            uint64_t c4 = base_chi4;
                            for (int bi = 0; bi < n_new_c4; bi++)
                                if ((bm >> bi) & 1) c4 |= (1ULL << new_c4_tid[bi]);
                            F7.chi4 = c4;

                            int ok6 = 1;
                            for (int dv = 0; dv < 6; dv++) {
                                Flag sub6;
                                restrict_6(&F7, dv, &sub6);
                                Key k6 = canonical_key(&sub6);
                                if (!hs_contains(&valid6, &k6)) { ok6 = 0; break; }
                            }
                            if (!ok6) continue;
                            n_sub6_ok++;
                            if (!check_ht_7(&F7)) continue;
                            n_ht_ok++;
                            Key k7 = canonical_key(&F7);
                            if (hs_insert(&seen7, &k7)) {
                                fwrite(&F7, sizeof(Flag), 1, fout);
                            }
                        }
                    }
                }
            }
        }
        double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
        int tp[3] = {p0, p1, p2}; tp[tasks[ti].cols[0]]++;
        printf("  part (%d,%d,%d): %zu unique admissible m=7 flags (rot_ok=%lld, sub6_ok=%lld, ht_ok=%lld) in %.2fs\n",
               tp[0], tp[1], tp[2], seen7.size, n_rot_ok, n_sub6_ok, n_ht_ok, dt);
        fflush(stdout);
        total_m7 += seen7.size;
        free(seen7.keys); free(seen7.used);
    }
    fclose(fout);
    printf("TOTAL m=7 admissible reduced flags = %zu (saved to flags_m7.bin)\n", total_m7);
    free(valid6.keys); free(valid6.used);
    free(valid6_rots.keys); free(valid6_rots.used);
    return 0;
}
