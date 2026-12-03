/*
 * 4-thread Parallel EXACT enumerator for ALL admissible 2-color bipartite m=8 good drawings
 * ((8,0), (7,1), (6,2), (5,3), (4,4)) by extending the 888 valid 2-color m=7 flags in flags_m7.bin!
 * Uses 4 pthreads (using 4 POSIX threads) + thread-local buffers merged under mutex!
 * Outputs: flags_bip_m8.bin (argv[2])
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

typedef struct {
    int V;
    uint8_t cols[7];
    uint8_t deg[7];
    uint8_t rots[7][7];
    uint64_t chi4;
} Flag7;

typedef struct {
    uint8_t n0, n1;
    uint8_t rots0[8][8];
    uint8_t rots1[8][8];
    uint64_t chi4;
} BipFlag;

typedef struct {
    uint8_t b[44];
} BKey;

static int pair_cnt[9];
static int perms[7][720][6];
static int nperms[7] = {1, 1, 2, 6, 24, 120, 720};
static int t4_7[7][7][7][7];

static void init_tables(void) {
    for (int n = 0; n <= 8; n++) pair_cnt[n] = n * (n - 1) / 2;
    int id = 0;
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++)
        t4_7[a][b][c][d] = id++;
    for (int k = 1; k <= 6; k++) {
        int p[6]; for (int i = 0; i < k; i++) p[i] = i;
        int cnt = 0;
        while (1) {
            for (int i = 0; i < k; i++) perms[k][cnt][i] = p[i];
            cnt++;
            int i = k - 2; while (i >= 0 && p[i] > p[i+1]) i--;
            if (i < 0) break;
            int j = k - 1; while (p[j] < p[i]) j--;
            int t = p[i]; p[i] = p[j]; p[j] = t;
            for (int l = i+1, r = k-1; l < r; l++, r--) { t = p[l]; p[l] = p[r]; p[r] = t; }
        }
    }
}

static inline int pid(int i, int j, int n) {
    if (i > j) { int t = i; i = j; j = t; }
    return (i * (2 * n - 1 - i)) / 2 + (j - i - 1);
}
static inline int c4_bit(int i1, int i2, int j1, int j2, int n0, int n1) {
    return pid(i1, i2, n0) * pair_cnt[n1] + pid(j1, j2, n1);
}

static BKey canon_bip(const BipFlag *F, int include_chi4) {
    int n0 = F->n0, n1 = F->n1;
    BKey best;
    memset(&best, 0, sizeof(BKey));
    if (n1 <= 1) { best.b[0] = (uint8_t)n0; best.b[1] = (uint8_t)n1; return best; }
    int has_best = 0;
    int c4_i1[36], c4_i2[36], c4_j1[36], c4_j2[36], nc4 = 0;
    if (include_chi4 && F->chi4) {
        int pc1 = pair_cnt[n1];
        for (int i1 = 0; i1 < n0; i1++)
            for (int i2 = i1 + 1; i2 < n0; i2++) {
                int p0 = pid(i1, i2, n0) * pc1;
                for (int j1 = 0; j1 < n1; j1++)
                    for (int j2 = j1 + 1; j2 < n1; j2++) {
                        if ((F->chi4 >> (p0 + pid(j1, j2, n1))) & 1ULL) {
                            c4_i1[nc4] = i1; c4_i2[nc4] = i2;
                            c4_j1[nc4] = j1; c4_j2[nc4] = j2;
                            nc4++;
                        }
                    }
            }
    }
    int max_sw = (n0 == n1) ? 2 : 1;
    for (int sw = 0; sw < max_sw; sw++) {
        for (int mir = 0; mir < 2; mir++) {
            for (int a0 = 0; a0 < n0; a0++) {
                const uint8_t *ra0 = sw ? F->rots1[a0] : F->rots0[a0];
                for (int start_b = 0; start_b < n1; start_b++) {
                    int permB[8], invB[8], permA[8], invA[8];
                    for (int k = 0; k < n1; k++) {
                        int idx = mir ? ((start_b - k + n1) % n1) : ((start_b + k) % n1);
                        int ob = ra0[idx]; permB[k] = ob; invB[ob] = k;
                    }
                    int b0 = permB[0];
                    const uint8_t *rb0 = sw ? F->rots0[b0] : F->rots1[b0];
                    int start_a = 0; while (rb0[start_a] != a0) start_a++;
                    for (int k = 0; k < n0; k++) {
                        int idx = mir ? ((start_a - k + n0) % n0) : ((start_a + k) % n0);
                        int oa = rb0[idx]; permA[k] = oa; invA[oa] = k;
                    }
                    BKey cand;
                    memset(&cand, 0, sizeof(BKey));
                    int p = 0;
                    cand.b[p++] = (uint8_t)n0; cand.b[p++] = (uint8_t)n1;
                    for (int na = 1; na < n0; na++) {
                        int oa = permA[na];
                        const uint8_t *r = sw ? F->rots1[oa] : F->rots0[oa];
                        int tmp[8], minv = 99, mini = 0;
                        for (int j = 0; j < n1; j++) {
                            int ob = mir ? r[n1 - 1 - j] : r[j];
                            int nb = invB[ob]; tmp[j] = nb;
                            if (nb < minv) { minv = nb; mini = j; }
                        }
                        for (int j = 0; j < n1; j++) cand.b[p++] = (uint8_t)tmp[(mini + j) % n1];
                    }
                    for (int nb = 1; nb < n1; nb++) {
                        int ob = permB[nb];
                        const uint8_t *r = sw ? F->rots0[ob] : F->rots1[ob];
                        int tmp[8], minv = 99, mini = 0;
                        for (int j = 0; j < n0; j++) {
                            int oa = mir ? r[n0 - 1 - j] : r[j];
                            int na = invA[oa]; tmp[j] = na;
                            if (na < minv) { minv = na; mini = j; }
                        }
                        for (int j = 0; j < n0; j++) cand.b[p++] = (uint8_t)tmp[(mini + j) % n0];
                    }
                    if (include_chi4) {
                        uint64_t nchi = 0;
                        int pc1 = pair_cnt[n1];
                        for (int k = 0; k < nc4; k++) {
                            int ni1, ni2, nj1, nj2;
                            if (!sw) { ni1 = invA[c4_i1[k]]; ni2 = invA[c4_i2[k]]; nj1 = invB[c4_j1[k]]; nj2 = invB[c4_j2[k]]; }
                            else { ni1 = invA[c4_j1[k]]; ni2 = invA[c4_j2[k]]; nj1 = invB[c4_i1[k]]; nj2 = invB[c4_i2[k]]; }
                            nchi |= (1ULL << (pid(ni1, ni2, n0) * pc1 + pid(nj1, nj2, n1)));
                        }
                        for (int j = 0; j < 5; j++) cand.b[p++] = (uint8_t)((nchi >> (8 * j)) & 0xFF);
                    }
                    if (!has_best || memcmp(cand.b, best.b, sizeof(BKey)) < 0) { best = cand; has_best = 1; }
                }
            }
        }
    }
    return best;
}

typedef struct { BKey *keys; uint8_t *used; size_t cap; size_t size; } BHash;
static inline uint64_t hash_bkey(const BKey *k) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < (int)sizeof(BKey); i++) { h ^= k->b[i]; h *= 1099511628211ULL; }
    return h;
}
static void bh_init(BHash *h, size_t cap) {
    h->cap = cap; h->size = 0;
    h->keys = (BKey *)calloc(cap, sizeof(BKey));
    h->used = (uint8_t *)calloc(cap, 1);
}
static void bh_free(BHash *h) { free(h->keys); free(h->used); }
static inline int bh_contains(const BHash *h, const BKey *k) {
    size_t mask = h->cap - 1, idx = (size_t)hash_bkey(k) & mask;
    while (h->used[idx]) {
        if (memcmp(h->keys[idx].b, k->b, sizeof(BKey)) == 0) return 1;
        idx = (idx + 1) & mask;
    }
    return 0;
}
static int bh_insert(BHash *h, const BKey *k) {
    size_t mask = h->cap - 1, idx = (size_t)hash_bkey(k) & mask;
    while (h->used[idx]) {
        if (memcmp(h->keys[idx].b, k->b, sizeof(BKey)) == 0) return 0;
        idx = (idx + 1) & mask;
    }
    h->used[idx] = 1; h->keys[idx] = *k; h->size++;
    return 1;
}

static void restrict_bip(const BipFlag *F, int del_part, int del_idx, BipFlag *out) {
    int n0 = F->n0, n1 = F->n1;
    int m0 = n0 - (del_part == 0), m1 = n1 - (del_part == 1);
    int swap = (m0 < m1);
    int map0[8], map1[8], c = 0;
    for (int i = 0; i < n0; i++) map0[i] = (del_part == 0 && i == del_idx) ? -1 : c++;
    c = 0;
    for (int j = 0; j < n1; j++) map1[j] = (del_part == 1 && j == del_idx) ? -1 : c++;
    out->n0 = (uint8_t)(swap ? m1 : m0);
    out->n1 = (uint8_t)(swap ? m0 : m1);
    for (int i = 0; i < n0; i++) {
        if (map0[i] < 0) continue;
        int ni = map0[i], nd = 0;
        uint8_t *dst = swap ? out->rots1[ni] : out->rots0[ni];
        for (int k = 0; k < n1; k++) { int oj = F->rots0[i][k]; if (map1[oj] >= 0) dst[nd++] = (uint8_t)map1[oj]; }
    }
    for (int j = 0; j < n1; j++) {
        if (map1[j] < 0) continue;
        int nj = map1[j], nd = 0;
        uint8_t *dst = swap ? out->rots0[nj] : out->rots1[nj];
        for (int k = 0; k < n0; k++) { int oi = F->rots1[j][k]; if (map0[oi] >= 0) dst[nd++] = (uint8_t)map0[oi]; }
    }
    uint64_t nchi = 0;
    int pc1 = pair_cnt[n1], opc1 = pair_cnt[out->n1];
    for (int i1 = 0; i1 < n0; i1++) if (map0[i1] >= 0)
        for (int i2 = i1 + 1; i2 < n0; i2++) if (map0[i2] >= 0) {
            int p0 = pid(i1, i2, n0) * pc1;
            for (int j1 = 0; j1 < n1; j1++) if (map1[j1] >= 0)
                for (int j2 = j1 + 1; j2 < n1; j2++) if (map1[j2] >= 0) {
                    if ((F->chi4 >> (p0 + pid(j1, j2, n1))) & 1ULL) {
                        int bi = swap
                            ? (pid(map1[j1], map1[j2], out->n0) * opc1 + pid(map0[i1], map0[i2], out->n1))
                            : (pid(map0[i1], map0[i2], out->n0) * opc1 + pid(map1[j1], map1[j2], out->n1));
                        nchi |= (1ULL << bi);
                    }
                }
        }
    out->chi4 = nchi;
}

static int check_ht_bip(const BipFlag *F) {
    int n0 = F->n0, n1 = F->n1;
    if (n1 < 3) return 1;
    int E = n0 * n1;
    int e_id[8][8];
    for (int i = 0; i < n0; i++) for (int j = 0; j < n1; j++) e_id[i][j] = i * n1 + j;
    int eu[16], ev[16];
    for (int i = 0; i < n0; i++) for (int j = 0; j < n1; j++) { int e = e_id[i][j]; eu[e] = i; ev[e] = n0 + j; }
    uint32_t zbasis[12]; int nz = 0;
    for (int i = 1; i < n0; i++)
        for (int j = 1; j < n1; j++)
            zbasis[nz++] = (1U << e_id[0][0]) | (1U << e_id[i][0]) | (1U << e_id[i][j]) | (1U << e_id[0][j]);
    int rot_pos[8][8];
    for (int i = 0; i < n0; i++) for (int k = 0; k < n1; k++) rot_pos[i][n0 + F->rots0[i][k]] = k;
    for (int j = 0; j < n1; j++) for (int k = 0; k < n0; k++) rot_pos[n0 + j][F->rots1[j][k]] = k;
    int p2b[16][16], p2ch[16][16];
    memset(p2b, -1, sizeof(p2b));
    int nblk = 0, pc1 = pair_cnt[n1];
    for (int i1 = 0; i1 < n0; i1++) for (int i2 = i1 + 1; i2 < n0; i2++) {
        int p0 = pid(i1, i2, n0) * pc1;
        for (int j1 = 0; j1 < n1; j1++) for (int j2 = j1 + 1; j2 < n1; j2++) {
            if (!((F->chi4 >> (p0 + pid(j1, j2, n1))) & 1ULL)) continue;
            int e1 = e_id[i1][j1], e2 = e_id[i2][j2], f1 = e_id[i1][j2], f2 = e_id[i2][j1];
            if (e1 > e2) { int t=e1;e1=e2;e2=t; } if (f1 > f2) { int t=f1;f1=f2;f2=t; }
            p2b[e1][e2] = nblk; p2ch[e1][e2] = 0; p2b[f1][f2] = nblk; p2ch[f1][f2] = 1; nblk++;
        }
    }
    uint64_t piv[64]; uint8_t prhs[64]; memset(piv, 0, sizeof(piv));
    for (int zi = 0; zi < nz; zi++) {
        uint32_t m1 = zbasis[zi];
        for (int zj = zi; zj < nz; zj++) {
            uint32_t m2 = zbasis[zj];
            uint64_t mask = 0; uint8_t rhs = 0;
            for (int e1 = 0; e1 < E; e1++) {
                if (!((m1 >> e1) & 1U)) continue;
                int u1 = eu[e1], v1 = ev[e1];
                for (int e2 = 0; e2 < E; e2++) {
                    if (!((m2 >> e2) & 1U)) continue;
                    if (e1 == e2) { rhs ^= 1; continue; }
                    int u2 = eu[e2], v2 = ev[e2];
                    if (u1 == u2) rhs ^= (rot_pos[u1][v1] < rot_pos[u1][v2]);
                    else if (u1 == v2) rhs ^= (rot_pos[u1][v1] < rot_pos[u1][u2]);
                    else if (v1 == u2) rhs ^= (rot_pos[v1][u1] < rot_pos[v1][v2]);
                    else if (v1 == v2) rhs ^= (rot_pos[v1][u1] < rot_pos[v1][u2]);
                    else {
                        int a = (e1 < e2) ? e1 : e2, b = (e1 < e2) ? e2 : e1;
                        int blk = p2b[a][b];
                        if (blk >= 0) { mask ^= (1ULL << blk); if (p2ch[a][b] == 0) rhs ^= 1; }
                    }
                }
            }
            while (mask) {
                int bit = 63 - __builtin_clzll(mask);
                if (piv[bit]) { mask ^= piv[bit]; rhs ^= prhs[bit]; }
                else { piv[bit] = mask; prhs[bit] = rhs; mask = 0; rhs = 0; break; }
            }
            if (rhs) return 0;
        }
    }
    return 1;
}

static BipFlag convert_flag7(const Flag7 *F) {
    int cnt[3] = {0, 0, 0}; for (int v = 0; v < 7; v++) cnt[F->cols[v]]++;
    int c0 = 0, c1 = 1;
    for (int c = 0; c < 3; c++) if (cnt[c] > cnt[c0]) c0 = c;
    c1 = (c0 == 0) ? 1 : 0;
    for (int c = 0; c < 3; c++) if (c != c0 && cnt[c] > cnt[c1]) c1 = c;
    int map[7], n0 = 0, n1 = 0;
    for (int v = 0; v < 7; v++) map[v] = (F->cols[v] == c0) ? n0++ : n1++;
    BipFlag B; memset(&B, 0, sizeof(B)); B.n0 = (uint8_t)n0; B.n1 = (uint8_t)n1;
    for (int v = 0; v < 7; v++) {
        if (F->cols[v] == c0) { int i = map[v]; for (int k = 0; k < F->deg[v]; k++) B.rots0[i][k] = (uint8_t)map[F->rots[v][k]]; }
        else { int j = map[v]; for (int k = 0; k < F->deg[v]; k++) B.rots1[j][k] = (uint8_t)map[F->rots[v][k]]; }
    }
    int v0[7], v1[7], k0 = 0, k1 = 0;
    for (int v = 0; v < 7; v++) { if (F->cols[v] == c0) v0[k0++] = v; else v1[k1++] = v; }
    uint64_t chi = 0; int pc1 = pair_cnt[n1];
    for (int i1 = 0; i1 < n0; i1++) for (int i2 = i1 + 1; i2 < n0; i2++) {
        int p0 = pid(i1, i2, n0) * pc1;
        for (int j1 = 0; j1 < n1; j1++) for (int j2 = j1 + 1; j2 < n1; j2++) {
            int xs[4] = {v0[i1], v0[i2], v1[j1], v1[j2]};
            for (int a=0;a<4;a++) for (int b=a+1;b<4;b++) if (xs[a]>xs[b]) { int t=xs[a];xs[a]=xs[b];xs[b]=t; }
            if ((F->chi4 >> t4_7[xs[0]][xs[1]][xs[2]][xs[3]]) & 1ULL) chi |= (1ULL << (p0 + pid(j1, j2, n1)));
        }
    }
    B.chi4 = chi; return B;
}

/* Read-only shared tables */
static BipFlag m7_bip[1000];
static int nm7 = 0;
static BHash valid7, valid7_rot, valid6;

/* Shared output state protected by mutex (only locked on unique batch flush!) */
static pthread_mutex_t out_mtx = PTHREAD_MUTEX_INITIALIZER;
static BHash seen8;
static FILE *fout = NULL;
static long long tot_rot = 0, tot_sub7 = 0, tot_ht = 0;
static int next_fi = 0;
static int cur_sn0, cur_sn1, cur_add_p, cur_tn0, cur_tn1;
static int cur_ns, cur_nn, cur_nbits;
static int cur_bit_table[8][10];
static double wall_t0 = 0.0;

static double now_sec(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

typedef struct {
    int tid;
    BipFlag work8;
    BKey *buf_keys;
    BipFlag *buf_flags;
    int buf_len, buf_cap;
    long long s_rot, s_sub7, s_ht;
} Worker;

static void flush_worker(Worker *W) {
    if (W->buf_len == 0) return;
    pthread_mutex_lock(&out_mtx);
    for (int i = 0; i < W->buf_len; i++) {
        if (bh_insert(&seen8, &W->buf_keys[i])) {
            fwrite(&W->buf_flags[i], sizeof(BipFlag), 1, fout);
        }
    }
    tot_rot += W->s_rot; tot_sub7 += W->s_sub7; tot_ht += W->s_ht;
    W->s_rot = W->s_sub7 = W->s_ht = 0;
    W->buf_len = 0;
    pthread_mutex_unlock(&out_mtx);
}

static void dfs_worker(Worker *W, int us, uint64_t cur_chi, const int valid_masks[3][64], const int n_valid[3]) {
    if (us == cur_ns) {
        W->work8.chi4 = cur_chi;
        /* Check remaining 7-vertex subflags!
         * For (4,4): deleting part1 j in {0,1,2} was ALREADY checked during us==1,2! Only check deleting part0 i in {0,1,2,3}!
         * (Deleting part1 j==3 is the source flag S itself, already valid!) */
        if (cur_tn0 == 4 && cur_tn1 == 4) {
            for (int i = 0; i < 4; i++) {
                BipFlag sub7; restrict_bip(&W->work8, 0, i, &sub7);
                BKey k7 = canon_bip(&sub7, 1);
                if (!bh_contains(&valid7, &k7)) return;
            }
        } else {
            for (int i = 0; i < cur_tn0; i++) {
                if (cur_add_p == 0 && i == cur_tn0 - 1) continue;
                BipFlag sub7; restrict_bip(&W->work8, 0, i, &sub7);
                BKey k7 = canon_bip(&sub7, 1);
                if (!bh_contains(&valid7, &k7)) return;
            }
            for (int j = 0; j < cur_tn1; j++) {
                if (cur_add_p == 1 && j == cur_tn1 - 1) continue;
                BipFlag sub7; restrict_bip(&W->work8, 1, j, &sub7);
                BKey k7 = canon_bip(&sub7, 1);
                if (!bh_contains(&valid7, &k7)) return;
            }
        }
        W->s_sub7++;
        if (!check_ht_bip(&W->work8)) return;
        W->s_ht++;
        BKey k8 = canon_bip(&W->work8, 1);
        if (W->buf_len == W->buf_cap) flush_worker(W);
        W->buf_keys[W->buf_len] = k8;
        W->buf_flags[W->buf_len] = W->work8;
        W->buf_len++;
        return;
    }

    if (cur_tn0 == 4 && cur_tn1 == 4) {
        /* Use pre-filtered K_{4,2}-valid masks for this us! */
        int nv = n_valid[us];
        for (int mi = 0; mi < nv; mi++) {
            int bm = valid_masks[us][mi];
            uint64_t nchi = cur_chi;
            for (int b = 0; b < 6; b++) if ((bm >> b) & 1) nchi |= (1ULL << cur_bit_table[us][b]);
            /* Check all induced K_{4,3} containing prev < us and us and 3! */
            int ok = 1;
            for (int prev = 0; prev < us; prev++) {
                int del_j = 3 - prev - us;
                W->work8.chi4 = nchi;
                BipFlag sub7; restrict_bip(&W->work8, 1, del_j, &sub7);
                BKey k7 = canon_bip(&sub7, 1);
                if (!bh_contains(&valid7, &k7)) { ok = 0; break; }
            }
            if (!ok) continue;
            dfs_worker(W, us + 1, nchi, valid_masks, n_valid);
        }
    } else {
        int nmask = 1 << cur_nbits;
        for (int bm = 0; bm < nmask; bm++) {
            uint64_t nchi = cur_chi;
            for (int b = 0; b < cur_nbits; b++) if ((bm >> b) & 1) nchi |= (1ULL << cur_bit_table[us][b]);
            if (cur_tn0 == 5 && cur_tn1 == 3) {
                int ok = 1;
                for (int prev = 0; prev < us; prev++) {
                    BipFlag k33; k33.n0 = 3; k33.n1 = 3;
                    int xv[3] = {prev, us, 4};
                    for (int a = 0; a < 3; a++) memcpy(k33.rots0[a], W->work8.rots0[xv[a]], 3);
                    for (int j = 0; j < 3; j++) {
                        int nd = 0;
                        for (int k = 0; k < 5; k++) {
                            int oi = W->work8.rots1[j][k];
                            if (oi == prev) k33.rots1[j][nd++] = 0;
                            else if (oi == us) k33.rots1[j][nd++] = 1;
                            else if (oi == 4) k33.rots1[j][nd++] = 2;
                        }
                    }
                    uint64_t c6 = 0;
                    for (int a1 = 0; a1 < 3; a1++) for (int a2 = a1 + 1; a2 < 3; a2++) {
                        int p0 = pid(a1, a2, 3) * 3;
                        for (int j1 = 0; j1 < 3; j1++) for (int j2 = j1 + 1; j2 < 3; j2++)
                            if ((nchi >> c4_bit(xv[a1], xv[a2], j1, j2, 5, 3)) & 1ULL) c6 |= (1ULL << (p0 + pid(j1, j2, 3)));
                    }
                    k33.chi4 = c6;
                    BKey kk = canon_bip(&k33, 1);
                    if (!bh_contains(&valid6, &kk)) { ok = 0; break; }
                }
                if (!ok) continue;
            }
            dfs_worker(W, us + 1, nchi, valid_masks, n_valid);
        }
    }
}

static void *worker_fn(void *arg) {
    Worker *W = (Worker *)arg;
    W->buf_cap = 4096; W->buf_len = 0;
    W->buf_keys = (BKey *)malloc(W->buf_cap * sizeof(BKey));
    W->buf_flags = (BipFlag *)malloc(W->buf_cap * sizeof(BipFlag));
    W->s_rot = W->s_sub7 = W->s_ht = 0;

    int deg_nbr = cur_ns;
    int ins_cnt = (deg_nbr <= 1) ? 1 : deg_nbr;
    int tot_ins = 1; for (int k = 0; k < cur_nn; k++) tot_ins *= ins_cnt;
    int nr_new = (cur_nn <= 2) ? 1 : nperms[cur_nn - 1];
    int spc1 = pair_cnt[cur_sn1], tpc1 = pair_cnt[cur_tn1];

    while (1) {
        int fi;
        pthread_mutex_lock(&out_mtx);
        while (next_fi < nm7 && (m7_bip[next_fi].n0 != cur_sn0 || m7_bip[next_fi].n1 != cur_sn1)) next_fi++;
        fi = next_fi;
        if (fi < nm7) next_fi++;
        if (fi < nm7 && fi % 100 == 0 && cur_tn0 == 4) {
            printf("    [4,4] claimed fi=%d/%d | seen=%zu (%.1fs)\n", fi, nm7, seen8.size, now_sec() - wall_t0);
            fflush(stdout);
        }
        pthread_mutex_unlock(&out_mtx);
        if (fi >= nm7) break;

        const BipFlag *S = &m7_bip[fi];
        uint64_t base_c4 = 0;
        for (int i1 = 0; i1 < cur_sn0; i1++) for (int i2 = i1 + 1; i2 < cur_sn0; i2++) {
            int sp0 = pid(i1, i2, cur_sn0) * spc1, tp0 = pid(i1, i2, cur_tn0) * tpc1;
            for (int j1 = 0; j1 < cur_sn1; j1++) for (int j2 = j1 + 1; j2 < cur_sn1; j2++)
                if ((S->chi4 >> (sp0 + pid(j1, j2, cur_sn1))) & 1ULL) base_c4 |= (1ULL << (tp0 + pid(j1, j2, cur_tn1)));
        }

        for (int ic = 0; ic < tot_ins; ic++) {
            W->work8.n0 = (uint8_t)cur_tn0; W->work8.n1 = (uint8_t)cur_tn1;
            if (cur_add_p == 0) {
                for (int i = 0; i < cur_sn0; i++) memcpy(W->work8.rots0[i], S->rots0[i], cur_sn1);
                int tmp_ic = ic;
                for (int j = 0; j < cur_sn1; j++) {
                    int pos = tmp_ic % ins_cnt; tmp_ic /= ins_cnt;
                    for (int k = 0; k < pos; k++) W->work8.rots1[j][k] = S->rots1[j][k];
                    W->work8.rots1[j][pos] = (uint8_t)cur_sn0;
                    for (int k = pos; k < cur_sn0; k++) W->work8.rots1[j][k + 1] = S->rots1[j][k];
                }
            } else {
                for (int j = 0; j < cur_sn1; j++) memcpy(W->work8.rots1[j], S->rots1[j], cur_sn0);
                int tmp_ic = ic;
                for (int i = 0; i < cur_sn0; i++) {
                    int pos = tmp_ic % ins_cnt; tmp_ic /= ins_cnt;
                    for (int k = 0; k < pos; k++) W->work8.rots0[i][k] = S->rots0[i][k];
                    W->work8.rots0[i][pos] = (uint8_t)cur_sn1;
                    for (int k = pos; k < cur_sn1; k++) W->work8.rots0[i][k + 1] = S->rots0[i][k];
                }
            }

            for (int rni = 0; rni < nr_new; rni++) {
                uint8_t *rnew = (cur_add_p == 0) ? W->work8.rots0[cur_sn0] : W->work8.rots1[cur_sn1];
                if (cur_nn <= 2) { for (int k = 0; k < cur_nn; k++) rnew[k] = (uint8_t)k; }
                else { rnew[0] = 0; for (int k = 0; k < cur_nn - 1; k++) rnew[k + 1] = (uint8_t)(1 + perms[cur_nn - 1][rni][k]); }
                W->work8.chi4 = 0;

                int ok_r = 1;
                for (int i = 0; i < cur_tn0 && ok_r; i++) {
                    if (cur_add_p == 0 && i == cur_sn0) continue;
                    BipFlag s7; restrict_bip(&W->work8, 0, i, &s7);
                    BKey kr = canon_bip(&s7, 0);
                    if (!bh_contains(&valid7_rot, &kr)) ok_r = 0;
                }
                for (int j = 0; j < cur_tn1 && ok_r; j++) {
                    if (cur_add_p == 1 && j == cur_sn1) continue;
                    BipFlag s7; restrict_bip(&W->work8, 1, j, &s7);
                    BKey kr = canon_bip(&s7, 0);
                    if (!bh_contains(&valid7_rot, &kr)) ok_r = 0;
                }
                if (!ok_r) continue;
                W->s_rot++;

                int valid_masks[3][64], n_valid[3] = {0, 0, 0};
                if (cur_tn0 == 4 && cur_tn1 == 4) {
                    /* Precompute K_{4,2}-valid 6-bit masks for EACH us in {0,1,2} ONCE per rotation! */
                    int any_zero = 0;
                    for (int us = 0; us < 3; us++) {
                        BipFlag k42; k42.n0 = 4; k42.n1 = 2;
                        for (int i = 0; i < 4; i++) {
                            int nd = 0;
                            for (int k = 0; k < 4; k++) {
                                int oj = W->work8.rots0[i][k];
                                if (oj == us) k42.rots0[i][nd++] = 0;
                                else if (oj == 3) k42.rots0[i][nd++] = 1;
                            }
                        }
                        memcpy(k42.rots1[0], W->work8.rots1[us], 4);
                        memcpy(k42.rots1[1], W->work8.rots1[3], 4);
                        for (int bm = 0; bm < 64; bm++) {
                            k42.chi4 = (uint64_t)bm;
                            BKey kk = canon_bip(&k42, 1);
                            if (bh_contains(&valid6, &kk)) valid_masks[us][n_valid[us]++] = bm;
                        }
                        if (n_valid[us] == 0) { any_zero = 1; break; }
                    }
                    if (any_zero) continue;
                }
                dfs_worker(W, 0, base_c4, valid_masks, n_valid);
            }
        }
        flush_worker(W);
    }
    free(W->buf_keys); free(W->buf_flags);
    return NULL;
}

int main(int argc, char **argv) {
    const char *in_m7 = (argc > 1) ? argv[1] : "flags_m7.bin";
    const char *out_m8 = (argc > 2) ? argv[2] : "flags_bip_m8.bin";
    init_tables();
    FILE *f7 = fopen(in_m7, "rb");
    if (!f7) { perror("flags_m7.bin"); return 1; }
    bh_init(&valid7, 1 << 14); bh_init(&valid7_rot, 1 << 14); bh_init(&valid6, 1 << 10);
    Flag7 tmp;
    while (fread(&tmp, sizeof(Flag7), 1, f7) == 1) {
        int cnt[3] = {0, 0, 0}; for (int v = 0; v < 7; v++) cnt[tmp.cols[v]]++;
        if ((cnt[0] > 0) + (cnt[1] > 0) + (cnt[2] > 0) > 2) continue;
        BipFlag B = convert_flag7(&tmp);
        BKey k7 = canon_bip(&B, 1), kr = canon_bip(&B, 0);
        bh_insert(&valid7, &k7); bh_insert(&valid7_rot, &kr);
        for (int i = 0; i < B.n0; i++) { BipFlag s6; restrict_bip(&B, 0, i, &s6); BKey k6 = canon_bip(&s6, 1); bh_insert(&valid6, &k6); }
        for (int j = 0; j < B.n1; j++) { BipFlag s6; restrict_bip(&B, 1, j, &s6); BKey k6 = canon_bip(&s6, 1); bh_insert(&valid6, &k6); }
        m7_bip[nm7++] = B;
    }
    fclose(f7);
    int ht_pass7 = 0;
    for (int i = 0; i < nm7; i++) if (check_ht_bip(&m7_bip[i])) ht_pass7++;
    printf("Loaded %d m=7 2-color flags (unique=%zu, HT=%d/%d PASS, m=6 subflags=%zu).\n",
           nm7, valid7.size, ht_pass7, nm7, valid6.size);
    if (nm7 != (int)valid7.size || ht_pass7 != nm7) return 1;

    fout = fopen(out_m8, "wb");
    if (!fout) { perror("flags_bip_m8.bin"); return 1; }
    BipFlag triv;
    memset(&triv, 0, sizeof(triv)); triv.n0 = 8; triv.n1 = 0; fwrite(&triv, sizeof(BipFlag), 1, fout);
    memset(&triv, 0, sizeof(triv)); triv.n0 = 7; triv.n1 = 1;
    for (int i = 0; i < 7; i++) { triv.rots0[i][0] = 0; triv.rots1[0][i] = (uint8_t)i; }
    fwrite(&triv, sizeof(BipFlag), 1, fout);
    size_t total_m8 = 2;
    printf("  part (8,0): 1\n  part (7,1): 1\n"); fflush(stdout);

    int task_src[3][2] = {{5, 2}, {4, 3}, {4, 3}};
    int task_add[3]    = {0, 0, 1};
    int task_tgt[3][2] = {{6, 2}, {5, 3}, {4, 4}};
    size_t caps[3]     = {1 << 12, 1 << 18, 1 << 22};

    for (int ti = 0; ti < 3; ti++) {
        wall_t0 = now_sec();
        bh_init(&seen8, caps[ti]);
        tot_rot = tot_sub7 = tot_ht = 0;
        next_fi = 0;
        cur_sn0 = task_src[ti][0]; cur_sn1 = task_src[ti][1];
        cur_add_p = task_add[ti];
        cur_tn0 = task_tgt[ti][0]; cur_tn1 = task_tgt[ti][1];
        cur_ns = (cur_add_p == 0) ? cur_sn0 : cur_sn1;
        cur_nn = (cur_add_p == 0) ? cur_sn1 : cur_sn0;
        cur_nbits = pair_cnt[cur_nn];
        for (int us = 0; us < cur_ns; us++) {
            int b = 0;
            if (cur_add_p == 0) {
                for (int j1 = 0; j1 < cur_tn1; j1++) for (int j2 = j1 + 1; j2 < cur_tn1; j2++)
                    cur_bit_table[us][b++] = c4_bit(us, cur_tn0 - 1, j1, j2, cur_tn0, cur_tn1);
            } else {
                for (int i1 = 0; i1 < cur_tn0; i1++) for (int i2 = i1 + 1; i2 < cur_tn0; i2++)
                    cur_bit_table[us][b++] = c4_bit(i1, i2, us, cur_tn1 - 1, cur_tn0, cur_tn1);
            }
        }
        pthread_t th[4]; Worker ws[4];
        for (int t = 0; t < 4; t++) { ws[t].tid = t; pthread_create(&th[t], NULL, worker_fn, &ws[t]); }
        for (int t = 0; t < 4; t++) pthread_join(th[t], NULL);
        printf("  part (%d,%d): %zu unique admissible m=8 flags (rot=%lld, sub7=%lld, ht=%lld) in %.2fs [4 threads]\n",
               cur_tn0, cur_tn1, seen8.size, tot_rot, tot_sub7, tot_ht, now_sec() - wall_t0);
        fflush(stdout);
        total_m8 += seen8.size;
        bh_free(&seen8);
    }
    fclose(fout);
    printf("TOTAL 2-color bipartite m=8 admissible flags = %zu (saved to flags_bip_m8.bin)\n", total_m8);
    bh_free(&valid7); bh_free(&valid7_rot); bh_free(&valid6);
    return 0;
}
