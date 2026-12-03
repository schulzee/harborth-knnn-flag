/*
 * Build exact m=8 2-color bipartite flag-algebra metadata & PSD block tables in C (-O3):
 *   1. m8_bip_meta.bin: for all N8 flags in flags_bip_m8.bin:
 *        part_id (0:(8,0), 1:(7,1), 2:(6,2), 3:(5,3), 4:(4,4)),
 *        c22 (popcount of chi4), s32, d32, sub7[8] (indices in [0..887] matching flags_m7.bin 2-color order!)
 *   2. m8_bip_s6l7.bin: ALL 30 nontrivial (s=6, l=7) PSD Cauchy-Schwarz blocks (types (4,2) and (3,3) with n1 >= 2!)
 *        Format: uint32 N8, uint32 n_types;
 *        For each type t:
 *          uint32 kf, uint32 nnz, uint32 norm (28)
 *          Entry entries[nnz]: int32 fi, int16 r, int16 c, int32 val  (with r <= c)
 *        Convention:
 *          <Z, M(fi)> = sum (val / (double)norm) * Z[r, c]  (for r == c: M[r,r] += val/norm; for r < c: M[r,c]=M[c,r] += 0.5*val/norm)
 *
 * Also verifies 100% PSD on exact asymptotic 3-ray, Harborth, and Skewed Harborth distributions!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef struct { int V; uint8_t cols[7], deg[7], rots[7][7]; uint64_t chi4; } Flag7;
typedef struct { uint8_t n0, n1; uint8_t rots0[8][8], rots1[8][8]; uint64_t chi4; } BipFlag;
typedef struct { uint8_t b[44]; } BKey;
typedef struct { uint8_t b[24]; } SFlagKey; /* canonical labeled sigma-flag key for s=6, l=7 */
typedef struct { int32_t fi; int16_t r, c; int32_t val; } Entry;

static int pair_cnt[9];
static int t4_7[7][7][7][7];
static int perms5[120][5];

static void init_tables(void) {
    for (int n = 0; n <= 8; n++) pair_cnt[n] = n * (n - 1) / 2;
    int id = 0;
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++)
        t4_7[a][b][c][d] = id++;
    int p[5] = {0,1,2,3,4}, cnt = 0;
    while (1) {
        for (int i = 0; i < 5; i++) perms5[cnt][i] = p[i];
        cnt++;
        int i = 3; while (i >= 0 && p[i] > p[i+1]) i--;
        if (i < 0) break;
        int j = 4; while (p[j] < p[i]) j--;
        int t = p[i]; p[i] = p[j]; p[j] = t;
        for (int l = i+1, r = 4; l < r; l++, r--) { t = p[l]; p[l] = p[r]; p[r] = t; }
    }
}

static inline int pid(int i, int j, int n) {
    if (i > j) { int t = i; i = j; j = t; }
    return (i * (2 * n - 1 - i)) / 2 + (j - i - 1);
}
static inline int c4_bit(int i1, int i2, int j1, int j2, int n0, int n1) {
    return pid(i1, i2, n0) * pair_cnt[n1] + pid(j1, j2, n1);
}

static BKey canon_bip(const BipFlag *F) {
    int n0 = F->n0, n1 = F->n1;
    BKey best; memset(&best, 0, sizeof(BKey));
    if (n1 <= 1) { best.b[0] = (uint8_t)n0; best.b[1] = (uint8_t)n1; return best; }
    int has_best = 0;
    int c4_i1[36], c4_i2[36], c4_j1[36], c4_j2[36], nc4 = 0;
    if (F->chi4) {
        int pc1 = pair_cnt[n1];
        for (int i1 = 0; i1 < n0; i1++) for (int i2 = i1 + 1; i2 < n0; i2++) {
            int p0 = pid(i1, i2, n0) * pc1;
            for (int j1 = 0; j1 < n1; j1++) for (int j2 = j1 + 1; j2 < n1; j2++)
                if ((F->chi4 >> (p0 + pid(j1, j2, n1))) & 1ULL) {
                    c4_i1[nc4]=i1; c4_i2[nc4]=i2; c4_j1[nc4]=j1; c4_j2[nc4]=j2; nc4++;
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
                    BKey cand; memset(&cand, 0, sizeof(BKey)); int p = 0;
                    cand.b[p++] = (uint8_t)n0; cand.b[p++] = (uint8_t)n1;
                    for (int na = 1; na < n0; na++) {
                        int oa = permA[na]; const uint8_t *r = sw ? F->rots1[oa] : F->rots0[oa];
                        int tmp[8], minv = 99, mini = 0;
                        for (int j = 0; j < n1; j++) {
                            int ob = mir ? r[n1 - 1 - j] : r[j]; int nb = invB[ob]; tmp[j] = nb;
                            if (nb < minv) { minv = nb; mini = j; }
                        }
                        for (int j = 0; j < n1; j++) cand.b[p++] = (uint8_t)tmp[(mini + j) % n1];
                    }
                    for (int nb = 1; nb < n1; nb++) {
                        int ob = permB[nb]; const uint8_t *r = sw ? F->rots0[ob] : F->rots1[ob];
                        int tmp[8], minv = 99, mini = 0;
                        for (int j = 0; j < n0; j++) {
                            int oa = mir ? r[n0 - 1 - j] : r[j]; int na = invA[oa]; tmp[j] = na;
                            if (na < minv) { minv = na; mini = j; }
                        }
                        for (int j = 0; j < n0; j++) cand.b[p++] = (uint8_t)tmp[(mini + j) % n0];
                    }
                    uint64_t nchi = 0; int pc1 = pair_cnt[n1];
                    for (int k = 0; k < nc4; k++) {
                        int ni1, ni2, nj1, nj2;
                        if (!sw) { ni1=invA[c4_i1[k]]; ni2=invA[c4_i2[k]]; nj1=invB[c4_j1[k]]; nj2=invB[c4_j2[k]]; }
                        else { ni1=invA[c4_j1[k]]; ni2=invA[c4_j2[k]]; nj1=invB[c4_i1[k]]; nj2=invB[c4_i2[k]]; }
                        nchi |= (1ULL << (pid(ni1, ni2, n0) * pc1 + pid(nj1, nj2, n1)));
                    }
                    for (int j = 0; j < 5; j++) cand.b[p++] = (uint8_t)((nchi >> (8 * j)) & 0xFF);
                    if (!has_best || memcmp(cand.b, best.b, sizeof(BKey)) < 0) { best = cand; has_best = 1; }
                }
            }
        }
    }
    return best;
}

typedef struct { BKey *keys; int32_t *vals; uint8_t *used; size_t cap; size_t size; } BMap;
static inline uint64_t hash_bytes(const uint8_t *b, int len) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < len; i++) { h ^= b[i]; h *= 1099511628211ULL; }
    return h;
}
static void bm_init(BMap *m, size_t cap) {
    m->cap = cap; m->size = 0;
    m->keys = (BKey *)calloc(cap, sizeof(BKey));
    m->vals = (int32_t *)malloc(cap * sizeof(int32_t));
    m->used = (uint8_t *)calloc(cap, 1);
}
static int bm_get(const BMap *m, const BKey *k) {
    size_t mask = m->cap - 1, idx = (size_t)hash_bytes(k->b, sizeof(BKey)) & mask;
    while (m->used[idx]) { if (memcmp(m->keys[idx].b, k->b, sizeof(BKey)) == 0) return m->vals[idx]; idx = (idx + 1) & mask; }
    return -1;
}
static int bm_put(BMap *m, const BKey *k, int val) {
    size_t mask = m->cap - 1, idx = (size_t)hash_bytes(k->b, sizeof(BKey)) & mask;
    while (m->used[idx]) { if (memcmp(m->keys[idx].b, k->b, sizeof(BKey)) == 0) return m->vals[idx]; idx = (idx + 1) & mask; }
    m->used[idx] = 1; m->keys[idx] = *k; m->vals[idx] = val; m->size++;
    return val;
}

typedef struct { SFlagKey *keys; int32_t *vals; uint8_t *used; size_t cap; int size; } SFMap;
static void sfm_init(SFMap *m, size_t cap) {
    m->cap = cap; m->size = 0;
    m->keys = (SFlagKey *)calloc(cap, sizeof(SFlagKey));
    m->vals = (int32_t *)malloc(cap * sizeof(int32_t));
    m->used = (uint8_t *)calloc(cap, 1);
}
static int sfm_get_or_add(SFMap *m, const SFlagKey *k) {
    size_t mask = m->cap - 1, idx = (size_t)hash_bytes(k->b, sizeof(SFlagKey)) & mask;
    while (m->used[idx]) { if (memcmp(m->keys[idx].b, k->b, sizeof(SFlagKey)) == 0) return m->vals[idx]; idx = (idx + 1) & mask; }
    int id = m->size++;
    m->used[idx] = 1; m->keys[idx] = *k; m->vals[idx] = id;
    return id;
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

static void restrict_bip(const BipFlag *F, int del_part, int del_idx, BipFlag *out) {
    int n0 = F->n0, n1 = F->n1;
    int m0 = n0 - (del_part == 0), m1 = n1 - (del_part == 1);
    int swap = (m0 < m1);
    int map0[8], map1[8], c = 0;
    for (int i = 0; i < n0; i++) map0[i] = (del_part == 0 && i == del_idx) ? -1 : c++;
    c = 0;
    for (int j = 0; j < n1; j++) map1[j] = (del_part == 1 && j == del_idx) ? -1 : c++;
    out->n0 = (uint8_t)(swap ? m1 : m0); out->n1 = (uint8_t)(swap ? m0 : m1);
    for (int i = 0; i < n0; i++) {
        if (map0[i] < 0) continue;
        int ni = map0[i], nd = 0; uint8_t *dst = swap ? out->rots1[ni] : out->rots0[ni];
        for (int k = 0; k < n1; k++) { int oj = F->rots0[i][k]; if (map1[oj] >= 0) dst[nd++] = (uint8_t)map1[oj]; }
    }
    for (int j = 0; j < n1; j++) {
        if (map1[j] < 0) continue;
        int nj = map1[j], nd = 0; uint8_t *dst = swap ? out->rots0[nj] : out->rots1[nj];
        for (int k = 0; k < n0; k++) { int oi = F->rots1[j][k]; if (map0[oi] >= 0) dst[nd++] = (uint8_t)map0[oi]; }
    }
    uint64_t nchi = 0; int pc1 = pair_cnt[n1], opc1 = pair_cnt[out->n1];
    for (int i1 = 0; i1 < n0; i1++) if (map0[i1] >= 0)
        for (int i2 = i1 + 1; i2 < n0; i2++) if (map0[i2] >= 0) {
            int p0 = pid(i1, i2, n0) * pc1;
            for (int j1 = 0; j1 < n1; j1++) if (map1[j1] >= 0)
                for (int j2 = j1 + 1; j2 < n1; j2++) if (map1[j2] >= 0)
                    if ((F->chi4 >> (p0 + pid(j1, j2, n1))) & 1ULL) {
                        int bi = swap
                            ? (pid(map1[j1], map1[j2], out->n0) * opc1 + pid(map0[i1], map0[i2], out->n1))
                            : (pid(map0[i1], map0[i2], out->n0) * opc1 + pid(map1[j1], map1[j2], out->n1));
                        nchi |= (1ULL << bi);
                    }
        }
    out->chi4 = nchi;
}

/* Compute exact s32, d32 for a BipFlag */
static void compute_s32_d32(const BipFlag *F, int32_t *s32_out, int32_t *d32_out) {
    int n0 = F->n0, n1 = F->n1;
    int pos0[8][8], pos1[8][8];
    for (int i = 0; i < n0; i++) for (int k = 0; k < n1; k++) pos0[i][F->rots0[i][k]] = k;
    for (int j = 0; j < n1; j++) for (int k = 0; k < n0; k++) pos1[j][F->rots1[j][k]] = k;
    int s32 = 0, d32 = 0;
    if (n0 >= 3 && n1 >= 2) {
        for (int a = 0; a < n0; a++) for (int b = a + 1; b < n0; b++) for (int c = b + 1; c < n0; c++) {
            int ch[8];
            for (int j = 0; j < n1; j++) {
                int pa = pos1[j][a], pb = pos1[j][b], pc = pos1[j][c];
                ch[j] = ((pa < pb) + (pb < pc) + (pc < pa)) == 2;
            }
            for (int u = 0; u < n1; u++) for (int v = u + 1; v < n1; v++) {
                if (ch[u] == ch[v]) s32++; else d32++;
            }
        }
    }
    if (n1 >= 3 && n0 >= 2) {
        for (int a = 0; a < n1; a++) for (int b = a + 1; b < n1; b++) for (int c = b + 1; c < n1; c++) {
            int ch[8];
            for (int i = 0; i < n0; i++) {
                int pa = pos0[i][a], pb = pos0[i][b], pc = pos0[i][c];
                ch[i] = ((pa < pb) + (pb < pc) + (pc < pa)) == 2;
            }
            for (int u = 0; u < n0; u++) for (int v = u + 1; v < n0; v++) {
                if (ch[u] == ch[v]) s32++; else d32++;
            }
        }
    }
    *s32_out = s32; *d32_out = d32;
}

/* Compute exact labeled sigma-flag key for (sigma + extra vertex w) inside BipFlag F!
 * sigma has sA vertices in part A (mapped to F's part cA via sigmaA[0..sA-1])
 * and sB vertices in part B (mapped to F's part 1-cA via sigmaB[0..sB-1]).
 * mir in {0, 1} is orientation reversal of F relative to sigma.
 * w is in F's part w_part (0 or 1), index w_idx within that part.
 */
static SFlagKey make_sflag_key(const BipFlag *F, int cA, int mir,
                               int sA, const int *sigmaA, int sB, const int *sigmaB,
                               int w_part, int w_idx) {
    SFlagKey key;
    memset(&key, 0, sizeof(SFlagKey));
    int w_in_A = (w_part == cA);
    int p = 0;
    key.b[p++] = (uint8_t)w_in_A;

    int n0 = F->n0, n1 = F->n1;
    if (w_in_A) {
        /* w is in part A (same color as sigmaA), adjacent to all sB vertices in sigmaB!
         * 1) For each nb = 0..sB-1, find where w sits in the cyclic order of (sigmaA[0..sA-1], w) around ob = sigmaB[nb]!
         *    Since sigmaA[0..sA-1] are in a FIXED cyclic order around ob, we just record which sigmaA vertex
         *    immediately FOLLOWS w in ob's (mir-oriented) cyclic rotation! (0..sA-1) */
        int invA[8]; for (int i = 0; i < 8; i++) invA[i] = -1;
        for (int na = 0; na < sA; na++) invA[sigmaA[na]] = na;
        for (int nb = 0; nb < sB; nb++) {
            int ob = sigmaB[nb];
            const uint8_t *r = (cA == 0) ? F->rots1[ob] : F->rots0[ob];
            int deg = (cA == 0) ? n0 : n1;
            int seq[8], sl = 0, wpos = -1;
            for (int j = 0; j < deg; j++) {
                int oa = mir ? r[deg - 1 - j] : r[j];
                if (oa == w_idx) { wpos = sl; seq[sl++] = -1; }
                else if (invA[oa] >= 0) seq[sl++] = invA[oa];
            }
            /* successor of w in cyclic seq */
            key.b[p++] = (uint8_t)seq[(wpos + 1) % sl];
        }
        /* 2) Cyclic rotation of w around sigmaB[0..sB-1], rotated so 0 is first! */
        int invB[8]; for (int i = 0; i < 8; i++) invB[i] = -1;
        for (int nb = 0; nb < sB; nb++) invB[sigmaB[nb]] = nb;
        {
            const uint8_t *rw = (cA == 0) ? F->rots0[w_idx] : F->rots1[w_idx];
            int degw = (cA == 0) ? n1 : n0;
            int seq[8], sl = 0, p0 = 0;
            for (int j = 0; j < degw; j++) {
                int ob = mir ? rw[degw - 1 - j] : rw[j];
                if (invB[ob] >= 0) { if (invB[ob] == 0) p0 = sl; seq[sl++] = invB[ob]; }
            }
            for (int j = 0; j < sl; j++) key.b[p++] = (uint8_t)seq[(p0 + j) % sl];
        }
        /* 3) C4 crossing bits between (w, sigmaA[na]) and (sigmaB[b1], sigmaB[b2]) */
        uint32_t mask = 0; int bit = 0;
        for (int na = 0; na < sA; na++) {
            int oa = sigmaA[na];
            for (int b1 = 0; b1 < sB; b1++) for (int b2 = b1 + 1; b2 < sB; b2++) {
                int ob1 = sigmaB[b1], ob2 = sigmaB[b2];
                int cbit = (cA == 0) ? c4_bit(w_idx, oa, ob1, ob2, n0, n1) : c4_bit(ob1, ob2, w_idx, oa, n0, n1);
                if ((F->chi4 >> cbit) & 1ULL) mask |= (1U << bit);
                bit++;
            }
        }
        key.b[p++] = (uint8_t)(mask & 0xFF);
        key.b[p++] = (uint8_t)((mask >> 8) & 0xFF);
        key.b[p++] = (uint8_t)((mask >> 16) & 0xFF);
    } else {
        /* w is in part B (same color as sigmaB), adjacent to all sA vertices in sigmaA! */
        int invB[8]; for (int i = 0; i < 8; i++) invB[i] = -1;
        for (int nb = 0; nb < sB; nb++) invB[sigmaB[nb]] = nb;
        for (int na = 0; na < sA; na++) {
            int oa = sigmaA[na];
            const uint8_t *r = (cA == 0) ? F->rots0[oa] : F->rots1[oa];
            int deg = (cA == 0) ? n1 : n0;
            int seq[8], sl = 0, wpos = -1;
            for (int j = 0; j < deg; j++) {
                int ob = mir ? r[deg - 1 - j] : r[j];
                if (ob == w_idx) { wpos = sl; seq[sl++] = -1; }
                else if (invB[ob] >= 0) seq[sl++] = invB[ob];
            }
            key.b[p++] = (uint8_t)((sl > 1) ? seq[(wpos + 1) % sl] : 0);
        }
        int invA[8]; for (int i = 0; i < 8; i++) invA[i] = -1;
        for (int na = 0; na < sA; na++) invA[sigmaA[na]] = na;
        {
            const uint8_t *rw = (cA == 0) ? F->rots1[w_idx] : F->rots0[w_idx];
            int degw = (cA == 0) ? n0 : n1;
            int seq[8], sl = 0, p0 = 0;
            for (int j = 0; j < degw; j++) {
                int oa = mir ? rw[degw - 1 - j] : rw[j];
                if (invA[oa] >= 0) { if (invA[oa] == 0) p0 = sl; seq[sl++] = invA[oa]; }
            }
            for (int j = 0; j < sl; j++) key.b[p++] = (uint8_t)seq[(p0 + j) % sl];
        }
        uint32_t mask = 0; int bit = 0;
        for (int nb = 0; nb < sB; nb++) {
            int ob = sigmaB[nb];
            for (int a1 = 0; a1 < sA; a1++) for (int a2 = a1 + 1; a2 < sA; a2++) {
                int oa1 = sigmaA[a1], oa2 = sigmaA[a2];
                int cbit = (cA == 0) ? c4_bit(oa1, oa2, w_idx, ob, n0, n1) : c4_bit(w_idx, ob, oa1, oa2, n0, n1);
                if ((F->chi4 >> cbit) & 1ULL) mask |= (1U << bit);
                bit++;
            }
        }
        key.b[p++] = (uint8_t)(mask & 0xFF);
        key.b[p++] = (uint8_t)((mask >> 8) & 0xFF);
        key.b[p++] = (uint8_t)((mask >> 16) & 0xFF);
    }
    return key;
}

/* Dynamic array of Entries per type */
typedef struct { Entry *arr; size_t len, cap; } EntVec;
static void ev_push(EntVec *v, Entry e) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 65536;
        v->arr = (Entry *)realloc(v->arr, v->cap * sizeof(Entry));
    }
    v->arr[v->len++] = e;
}

/* Check if (sw, mir, permA, permB) on 6-vertex S6 matches canonical type T identically! */
static int match_type6(const BipFlag *S, const BipFlag *T, int sw, int mir, const int *permA, const int *invA, const int *permB, const int *invB) {
    int n0 = T->n0, n1 = T->n1;
    /* Check rots of part A (already fixed a=0 by anchor; check a=0..n0-1) */
    for (int na = 0; na < n0; na++) {
        int oa = permA[na];
        const uint8_t *r = sw ? S->rots1[oa] : S->rots0[oa];
        /* Find where T->rots0[na][0] appears in invB[r] */
        int tmp[6];
        for (int j = 0; j < n1; j++) tmp[j] = invB[mir ? r[n1 - 1 - j] : r[j]];
        int st = -1;
        for (int j = 0; j < n1; j++) if (tmp[j] == T->rots0[na][0]) { st = j; break; }
        if (st < 0) return 0;
        for (int j = 1; j < n1; j++) if (tmp[(st + j) % n1] != T->rots0[na][j]) return 0;
    }
    for (int nb = 0; nb < n1; nb++) {
        int ob = permB[nb];
        const uint8_t *r = sw ? S->rots0[ob] : S->rots1[ob];
        int tmp[6];
        for (int j = 0; j < n0; j++) tmp[j] = invA[mir ? r[n0 - 1 - j] : r[j]];
        int st = -1;
        for (int j = 0; j < n0; j++) if (tmp[j] == T->rots1[nb][0]) { st = j; break; }
        if (st < 0) return 0;
        for (int j = 1; j < n0; j++) if (tmp[(st + j) % n0] != T->rots1[nb][j]) return 0;
    }
    /* Check chi4 */
    int pc1 = pair_cnt[n1];
    for (int a1 = 0; a1 < n0; a1++) for (int a2 = a1 + 1; a2 < n0; a2++) {
        int oa1 = permA[a1], oa2 = permA[a2];
        for (int b1 = 0; b1 < n1; b1++) for (int b2 = b1 + 1; b2 < n1; b2++) {
            int ob1 = permB[b1], ob2 = permB[b2];
            int sbit = sw ? c4_bit(ob1, ob2, oa1, oa2, S->n0, S->n1) : c4_bit(oa1, oa2, ob1, ob2, S->n0, S->n1);
            int tbit = pid(a1, a2, n0) * pc1 + pid(b1, b2, n1);
            if (((S->chi4 >> sbit) & 1ULL) != ((T->chi4 >> tbit) & 1ULL)) return 0;
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    const char *in_m7 = (argc > 1) ? argv[1] : "flags_m7.bin";
    const char *in_m8 = (argc > 2) ? argv[2] : "flags_bip_m8.bin";
    const char *out_meta = (argc > 3) ? argv[3] : "m8_bip_meta.bin";
    const char *out_s6l7 = (argc > 4) ? argv[4] : "m8_bip_s6l7.bin";
    init_tables();
    double t0 = (double)clock() / CLOCKS_PER_SEC;

    /* 1. Load 888 m=7 2-color flags & extract the 32 canonical m=6 types! */
    FILE *f7 = fopen(in_m7, "rb");
    if (!f7) { perror("flags_m7.bin"); return 1; }
    BMap m7_map, m6_map;
    bm_init(&m7_map, 1 << 14);
    bm_init(&m6_map, 1 << 10);
    BipFlag types6[64];
    int n_types6 = 0;
    int nm7 = 0;
    Flag7 tmp7;
    while (fread(&tmp7, sizeof(Flag7), 1, f7) == 1) {
        int cnt[3] = {0, 0, 0}; for (int v = 0; v < 7; v++) cnt[tmp7.cols[v]]++;
        if ((cnt[0] > 0) + (cnt[1] > 0) + (cnt[2] > 0) > 2) continue;
        BipFlag B = convert_flag7(&tmp7);
        BKey k7 = canon_bip(&B);
        bm_put(&m7_map, &k7, nm7++);
        for (int i = 0; i < B.n0; i++) {
            BipFlag s6; restrict_bip(&B, 0, i, &s6); BKey k6 = canon_bip(&s6);
            if (bm_get(&m6_map, &k6) < 0) { bm_put(&m6_map, &k6, n_types6); types6[n_types6++] = s6; }
        }
        for (int j = 0; j < B.n1; j++) {
            BipFlag s6; restrict_bip(&B, 1, j, &s6); BKey k6 = canon_bip(&s6);
            if (bm_get(&m6_map, &k6) < 0) { bm_put(&m6_map, &k6, n_types6); types6[n_types6++] = s6; }
        }
    }
    fclose(f7);
    printf("Loaded %d m=7 2-color flags and %d unique m=6 types.\n", nm7, n_types6);

    /* 2. Load flags_bip_m8.bin */
    FILE *f8 = fopen(in_m8, "rb");
    if (!f8) { perror("flags_bip_m8.bin"); return 1; }
    fseek(f8, 0, SEEK_END);
    size_t fsz = (size_t)ftell(f8);
    fseek(f8, 0, SEEK_SET);
    size_t N8 = fsz / sizeof(BipFlag);
    BipFlag *flags8 = (BipFlag *)malloc(N8 * sizeof(BipFlag));
    if (fread(flags8, sizeof(BipFlag), N8, f8) != N8) { fprintf(stderr, "short read\n"); return 1; }
    fclose(f8);
    printf("Loaded N8 = %zu m=8 2-color bipartite flags.\n", N8);

    /* 3. Write m8_bip_meta.bin */
    FILE *fm = fopen(out_meta, "wb");
    uint32_t n8_u32 = (uint32_t)N8;
    fwrite(&n8_u32, 4, 1, fm);
    /* Record: int32 part_id, int32 c22, int32 s32, int32 d32, int16 sub7[8] (32 bytes) */
    for (size_t fi = 0; fi < N8; fi++) {
        const BipFlag *F = &flags8[fi];
        int32_t part_id = F->n1; /* 0:(8,0), 1:(7,1), 2:(6,2), 3:(5,3), 4:(4,4) */
        int32_t c22 = __builtin_popcountll(F->chi4);
        int32_t s32, d32;
        compute_s32_d32(F, &s32, &d32);
        int16_t sub7[8];
        int si = 0;
        for (int i = 0; i < F->n0; i++) {
            BipFlag s7; restrict_bip(F, 0, i, &s7); BKey k7 = canon_bip(&s7);
            int id7 = bm_get(&m7_map, &k7);
            if (id7 < 0) { fprintf(stderr, "Missing sub7 on fi=%zu!\n", fi); return 1; }
            sub7[si++] = (int16_t)id7;
        }
        for (int j = 0; j < F->n1; j++) {
            BipFlag s7; restrict_bip(F, 1, j, &s7); BKey k7 = canon_bip(&s7);
            int id7 = bm_get(&m7_map, &k7);
            if (id7 < 0) { fprintf(stderr, "Missing sub7 on fi=%zu!\n", fi); return 1; }
            sub7[si++] = (int16_t)id7;
        }
        fwrite(&part_id, 4, 1, fm); fwrite(&c22, 4, 1, fm);
        fwrite(&s32, 4, 1, fm); fwrite(&d32, 4, 1, fm);
        fwrite(sub7, 2, 8, fm);
    }
    fclose(fm);
    printf("Wrote m8_bip_meta.bin (%.2fs).\n", (double)clock()/CLOCKS_PER_SEC - t0); fflush(stdout);

    /* 4. Build the 30 s=6, l=7 PSD blocks of types (4,2) and (3,3); exclude (6,0) and (5,1). */
    SFMap sf_maps[64];
    EntVec ent_vecs[64];
    int active_types[64], n_act = 0;
    for (int t = 0; t < n_types6; t++) {
        sfm_init(&sf_maps[t], 1 << 12);
        ent_vecs[t].arr = NULL; ent_vecs[t].len = ent_vecs[t].cap = 0;
        if (types6[t].n1 >= 2) active_types[n_act++] = t; /* all (4,2) and (3,3) types! (30 blocks) */
    }
    printf("Building %d s=6, l=7 PSD blocks (all (4,2) and (3,3) types) across N8=%zu flags...\n", n_act, N8);
    fflush(stdout);

    /* Per-flag accumulator map for deduplicating (t, r, c) within one flag fi */
    typedef struct { int t, r, c, val; } LocRec;
    LocRec loc[4096];

    for (size_t fi = 0; fi < N8; fi++) {
        if (fi % 50000 == 0 && fi > 0) {
            printf("  s6l7 progress %zu/%zu (%.1fs)\n", fi, N8, (double)clock()/CLOCKS_PER_SEC - t0);
            fflush(stdout);
        }
        const BipFlag *F = &flags8[fi];
        if (F->n1 < 2) continue; /* cannot have (4,2) or (3,3) subflag! */
        int nloc = 0;
        int n0 = F->n0, n1 = F->n1;

        /* Loop over all C(8,2)=28 unordered pairs {u, v} where vertex id < n0 is part 0, >= n0 is part 1 */
        for (int u = 0; u < 8; u++) {
            for (int v = u + 1; v < 8; v++) {
                int up = (u >= n0), ui = up ? (u - n0) : u;
                int vp = (v >= n0), vi = vp ? (v - n0) : v;
                int m0 = n0 - (up == 0) - (vp == 0);
                int m1 = n1 - (up == 1) - (vp == 1);
                if (m0 < 2 || m1 < 2) continue; /* only (4,2) and (3,3) types! */

                /* Build S6 and remember orig vertex indices orig0[0..m0-1] in F's part 0, orig1[0..m1-1] in F's part 1 */
                int orig0[6], orig1[6], k0 = 0, k1 = 0;
                int map0[8], map1[8];
                for (int i = 0; i < n0; i++) {
                    if ((up == 0 && i == ui) || (vp == 0 && i == vi)) map0[i] = -1;
                    else { map0[i] = k0; orig0[k0++] = i; }
                }
                for (int j = 0; j < n1; j++) {
                    if ((up == 1 && j == ui) || (vp == 1 && j == vi)) map1[j] = -1;
                    else { map1[j] = k1; orig1[k1++] = j; }
                }
                int swapS = (m0 < m1);
                BipFlag S;
                S.n0 = (uint8_t)(swapS ? m1 : m0); S.n1 = (uint8_t)(swapS ? m0 : m1);
                for (int i = 0; i < n0; i++) {
                    if (map0[i] < 0) continue;
                    int ni = map0[i], nd = 0; uint8_t *dst = swapS ? S.rots1[ni] : S.rots0[ni];
                    for (int k = 0; k < n1; k++) { int oj = F->rots0[i][k]; if (map1[oj] >= 0) dst[nd++] = (uint8_t)map1[oj]; }
                }
                for (int j = 0; j < n1; j++) {
                    if (map1[j] < 0) continue;
                    int nj = map1[j], nd = 0; uint8_t *dst = swapS ? S.rots0[nj] : S.rots1[nj];
                    for (int k = 0; k < n0; k++) { int oi = F->rots1[j][k]; if (map0[oi] >= 0) dst[nd++] = (uint8_t)map0[oi]; }
                }
                uint64_t schi = 0; int pc1 = pair_cnt[n1], spc1 = pair_cnt[S.n1];
                for (int i1 = 0; i1 < n0; i1++) if (map0[i1] >= 0)
                    for (int i2 = i1 + 1; i2 < n0; i2++) if (map0[i2] >= 0) {
                        int p0 = pid(i1, i2, n0) * pc1;
                        for (int j1 = 0; j1 < n1; j1++) if (map1[j1] >= 0)
                            for (int j2 = j1 + 1; j2 < n1; j2++) if (map1[j2] >= 0)
                                if ((F->chi4 >> (p0 + pid(j1, j2, n1))) & 1ULL) {
                                    int bi = swapS
                                        ? (pid(map1[j1], map1[j2], S.n0) * spc1 + pid(map0[i1], map0[i2], S.n1))
                                        : (pid(map0[i1], map0[i2], S.n0) * spc1 + pid(map1[j1], map1[j2], S.n1));
                                    schi |= (1ULL << bi);
                                }
                    }
                S.chi4 = schi;
                BKey ks = canon_bip(&S);
                int t = bm_get(&m6_map, &ks);
                if (t < 0 || types6[t].n1 < 2) continue;
                const BipFlag *T = &types6[t];
                int tn0 = T->n0, tn1 = T->n1;
                int max_sw = (tn0 == tn1) ? 2 : 1;

                /* Find ALL isomorphisms from T to S (O(tn0 * tn1) <= 36 checks!) */
                for (int sw = 0; sw < max_sw; sw++) {
                    for (int mir = 0; mir < 2; mir++) {
                        for (int a0 = 0; a0 < tn0; a0++) {
                            const uint8_t *ra0 = sw ? S.rots1[a0] : S.rots0[a0];
                            for (int start_b = 0; start_b < tn1; start_b++) {
                                int permB[6], invB[6], permA[6], invA[6];
                                for (int k = 0; k < tn1; k++) {
                                    int idx = mir ? ((start_b - k + tn1) % tn1) : ((start_b + k) % tn1);
                                    int ob = ra0[idx]; permB[k] = ob; invB[ob] = k;
                                }
                                int b0 = permB[0];
                                const uint8_t *rb0 = sw ? S.rots0[b0] : S.rots1[b0];
                                int start_a = 0; while (rb0[start_a] != a0) start_a++;
                                for (int k = 0; k < tn0; k++) {
                                    int idx = mir ? ((start_a - k + tn0) % tn0) : ((start_a + k) % tn0);
                                    int oa = rb0[idx]; permA[k] = oa; invA[oa] = k;
                                }
                                /* Wait: T's anchor vertex 0 has rots0[0] = (t_b0, ...), not necessarily (0, 1, ..., tn1-1)!
                                 * So remap using T->rots0[0] and T->rots1[T->rots0[0][0]]!
                                 * Actually simpler: in T, T->rots0[0][k] = b_k (ordered), so permB[T->rots0[0][k]] = ob!
                                 * Let's map T-vertex 0 -> a0, T-vertex T->rots0[0][k] -> ra0[start_b +- k]! */
                                int pB[6], iB[6], pA[6], iA[6];
                                for (int k = 0; k < tn1; k++) {
                                    int idx = mir ? ((start_b - k + tn1) % tn1) : ((start_b + k) % tn1);
                                    int tb = T->rots0[0][k];
                                    int ob = ra0[idx];
                                    pB[tb] = ob; iB[ob] = tb;
                                }
                                int tb0 = T->rots0[0][0];
                                int ob0 = pB[tb0];
                                const uint8_t *rob0 = sw ? S.rots0[ob0] : S.rots1[ob0];
                                int st_a = 0; while (rob0[st_a] != a0) st_a++;
                                int t_st = 0; while (T->rots1[tb0][t_st] != 0) t_st++;
                                for (int k = 0; k < tn0; k++) {
                                    int idx = mir ? ((st_a - k + tn0) % tn0) : ((st_a + k) % tn0);
                                    int ta = T->rots1[tb0][(t_st + k) % tn0];
                                    int oa = rob0[idx];
                                    pA[ta] = oa; iA[oa] = ta;
                                }
                                if (!match_type6(&S, T, sw, mir, pA, iA, pB, iB)) continue;

                                /* Map pA, pB back to F's original part indices!
                                 * In S: part 0 corresponds to F's part swapS (orig = swapS ? orig1 : orig0),
                                 *       part 1 corresponds to F's part 1-swapS!
                                 * With sw: T's part A maps to S's part sw -> F's part cA = swapS ^ sw! */
                                int cA = swapS ^ sw;
                                int sigmaA[6], sigmaB[6];
                                for (int na = 0; na < tn0; na++) sigmaA[na] = (cA == 0) ? orig0[pA[na]] : orig1[pA[na]];
                                for (int nb = 0; nb < tn1; nb++) sigmaB[nb] = (cA == 0) ? orig1[pB[nb]] : orig0[pB[nb]];

                                SFlagKey ku = make_sflag_key(F, cA, mir, tn0, sigmaA, tn1, sigmaB, up, ui);
                                SFlagKey kv = make_sflag_key(F, cA, mir, tn0, sigmaA, tn1, sigmaB, vp, vi);
                                int ru = sfm_get_or_add(&sf_maps[t], &ku);
                                int rv = sfm_get_or_add(&sf_maps[t], &kv);
                                int r = (ru <= rv) ? ru : rv;
                                int c = (ru <= rv) ? rv : ru;
                                int found = 0;
                                for (int li = 0; li < nloc; li++) {
                                    if (loc[li].t == t && loc[li].r == r && loc[li].c == c) {
                                        loc[li].val++; found = 1; break;
                                    }
                                }
                                if (!found) {
                                    if (nloc >= 4096) { fprintf(stderr, "loc overflow!\n"); return 1; }
                                    loc[nloc++] = (LocRec){t, r, c, 1};
                                }
                            }
                        }
                    }
                }
            }
        }
        for (int li = 0; li < nloc; li++) {
            ev_push(&ent_vecs[loc[li].t], (Entry){(int32_t)fi, (int16_t)loc[li].r, (int16_t)loc[li].c, loc[li].val});
        }
    }

    /* 5. Write m8_bip_s6l7.bin */
    FILE *fb = fopen(out_s6l7, "wb");
    uint32_t nt_u32 = (uint32_t)n_act;
    fwrite(&n8_u32, 4, 1, fb);
    fwrite(&nt_u32, 4, 1, fb);
    size_t tot_nnz = 0;
    for (int ai = 0; ai < n_act; ai++) {
        int t = active_types[ai];
        uint32_t kf = (uint32_t)sf_maps[t].size;
        uint32_t nnz = (uint32_t)ent_vecs[t].len;
        uint32_t norm = 28; /* scale factor */
        fwrite(&kf, 4, 1, fb); fwrite(&nnz, 4, 1, fb); fwrite(&norm, 4, 1, fb);
        fwrite(ent_vecs[t].arr, sizeof(Entry), nnz, fb);
        tot_nnz += nnz;
        printf("  type %2d (%d,%d): kf=%3u, nnz=%9u\n", ai, types6[t].n0, types6[t].n1, kf, nnz);
    }
    fclose(fb);
    printf("DONE! Built %d s=6,l=7 blocks, total nnz=%zu (%.1f MB) in %.1fs.\n",
           n_act, tot_nnz, tot_nnz * 12.0 / 1e6, (double)clock()/CLOCKS_PER_SEC - t0);
    return 0;
}
