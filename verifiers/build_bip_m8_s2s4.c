/*
 * Build ALL 6 exact (s=2, l=5) and (s=4, l=6) 2-color bipartite m=8 PSD blocks across N8=357,491 flags!
 * Types:
 *   Block 0: s=2, l=5, type (2, 0)
 *   Block 1: s=2, l=5, type (1, 1)
 *   Block 2: s=4, l=6, type (4, 0)
 *   Block 3: s=4, l=6, type (3, 1)
 *   Block 4: s=4, l=6, type (2, 2; cr=0)
 *   Block 5: s=4, l=6, type (2, 2; cr=1)
 *
 * Outputs: m8_bip_s2s4.bin (argv[2]) (same binary format as m8_bip_s6l7.bin!)
 * Single-threaded C (-O3) -> low thermal footprint, finishes in ~30-60s!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef struct { uint8_t n0, n1; uint8_t rots0[8][8], rots1[8][8]; uint64_t chi4; } BipFlag;
typedef struct { int32_t fi; int16_t r, c; int32_t val; } Entry;
typedef struct { uint8_t b[32]; } SFKey; /* exact labeled sigma-flag key for l <= 6 */

static int pair_cnt[9];
static inline int pid(int i, int j, int n) {
    if (i > j) { int t = i; i = j; j = t; }
    return (i * (2 * n - 1 - i)) / 2 + (j - i - 1);
}
static inline int c4_bit(int i1, int i2, int j1, int j2, int n0, int n1) {
    return pid(i1, i2, n0) * pair_cnt[n1] + pid(j1, j2, n1);
}

static inline uint64_t hash_sfk(const SFKey *k) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < 32; i++) { h ^= k->b[i]; h *= 1099511628211ULL; }
    return h;
}
typedef struct { SFKey *keys; int32_t *vals; uint8_t *used; size_t cap; int size; } SFMap;
static void sfm_init(SFMap *m, size_t cap) {
    m->cap = cap; m->size = 0;
    m->keys = (SFKey *)calloc(cap, sizeof(SFKey));
    m->vals = (int32_t *)malloc(cap * sizeof(int32_t));
    m->used = (uint8_t *)calloc(cap, 1);
}
static int sfm_get_or_add(SFMap *m, const SFKey *k) {
    size_t mask = m->cap - 1, idx = (size_t)hash_sfk(k) & mask;
    while (m->used[idx]) { if (memcmp(m->keys[idx].b, k->b, 32) == 0) return m->vals[idx]; idx = (idx + 1) & mask; }
    int id = m->size++;
    m->used[idx] = 1; m->keys[idx] = *k; m->vals[idx] = id;
    return id;
}

typedef struct { Entry *arr; size_t len, cap; } EntVec;
static void ev_push(EntVec *v, Entry e) {
    if (v->len == v->cap) { v->cap = v->cap ? v->cap * 2 : 65536; v->arr = (Entry *)realloc(v->arr, v->cap * sizeof(Entry)); }
    v->arr[v->len++] = e;
}

/* Encode exact canonical labeled sigma-flag key for induced subflag on vertices:
 *   labeled root S[0..s-1] (global vertex ids in 0..7, where <n0 is part 0, >=n0 is part 1)
 *   unlabeled extension U[0..nu-1] (nu = l - s in {2, 3})
 * with color orientation cA in {0, 1} (part cA is color A, part 1-cA is color B) and mirror mir in {0, 1}.
 * Minimizes lexicographically over ALL nu! permutations of U (keeping S fixed at 0..s-1)!
 */
static const int perms2[2][2] = {{0,1},{1,0}};
static const int perms3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

static SFKey make_sf_key(const BipFlag *F, int cA, int mir,
                         int s, const int *S, int nu, const int *U) {
    int n0 = F->n0, n1 = F->n1;
    int L = s + nu; /* 5 or 6 */
    int np = (nu == 2) ? 2 : 6;
    SFKey best; int has_best = 0;

    for (int pi = 0; pi < np; pi++) {
        int verts[6];
        for (int i = 0; i < s; i++) verts[i] = S[i];
        for (int i = 0; i < nu; i++) verts[s + i] = U[(nu == 2) ? perms2[pi][i] : perms3[pi][i]];

        /* Map global vertex id -> local id 0..L-1 */
        int inv[8]; for (int i = 0; i < 8; i++) inv[i] = -1;
        int lcol[6];
        for (int i = 0; i < L; i++) {
            inv[verts[i]] = i;
            int vp = (verts[i] >= n0);
            lcol[i] = (vp == cA) ? 0 : 1;
        }
        /* Early skip: force U vertices to be sorted by color (0 before 1)! */
        int bad_col = 0;
        for (int i = s; i + 1 < L; i++) if (lcol[i] > lcol[i + 1]) { bad_col = 1; break; }
        if (bad_col) continue;

        SFKey cand; memset(&cand, 0, sizeof(SFKey));
        int p = 0;
        for (int i = 0; i < L; i++) cand.b[p++] = (uint8_t)lcol[i];
        /* Rotations of every vertex i = 0..L-1 restricted to verts[0..L-1], normalized so smallest local nbr is first! */
        for (int i = 0; i < L; i++) {
            int gv = verts[i];
            int vp = (gv >= n0), vi = vp ? (gv - n0) : gv;
            const uint8_t *r = vp ? F->rots1[vi] : F->rots0[vi];
            int deg = vp ? n0 : n1;
            int seq[6], sl = 0, minv = 99, mini = 0;
            for (int j = 0; j < deg; j++) {
                int oj = mir ? r[deg - 1 - j] : r[j];
                int gu = vp ? oj : (n0 + oj);
                int lu = inv[gu];
                if (lu >= 0) {
                    seq[sl] = lu;
                    if (lu < minv) { minv = lu; mini = sl; }
                    sl++;
                }
            }
            for (int j = 0; j < sl; j++) cand.b[p++] = (uint8_t)seq[(mini + j) % sl];
        }
        /* C4 crossing bits on all local K_{2,2} 4-tuples (i1<i2 in color 0, j1<j2 in color 1) */
        int c0v[6], c1v[6], k0 = 0, k1 = 0;
        for (int i = 0; i < L; i++) { if (lcol[i] == 0) c0v[k0++] = verts[i]; else c1v[k1++] = verts[i]; }
        uint16_t cmask = 0; int bit = 0;
        for (int a = 0; a < k0; a++) for (int b = a + 1; b < k0; b++) {
            int ga = c0v[a], gb = c0v[b];
            int ia = (ga >= n0) ? (ga - n0) : ga, ib = (gb >= n0) ? (gb - n0) : gb;
            for (int c = 0; c < k1; c++) for (int d = c + 1; d < k1; d++) {
                int gc = c1v[c], gd = c1v[d];
                int jc = (gc >= n0) ? (gc - n0) : gc, jd = (gd >= n0) ? (gd - n0) : gd;
                int cbit = (cA == 0) ? c4_bit(ia, ib, jc, jd, n0, n1) : c4_bit(jc, jd, ia, ib, n0, n1);
                if ((F->chi4 >> cbit) & 1ULL) cmask |= (uint16_t)(1U << bit);
                bit++;
            }
        }
        cand.b[p++] = (uint8_t)(cmask & 0xFF);
        cand.b[p++] = (uint8_t)((cmask >> 8) & 0xFF);

        if (!has_best || memcmp(cand.b, best.b, 32) < 0) { best = cand; has_best = 1; }
    }
    return best;
}

typedef struct { int r, c, val; } LocRC;

static void add_loc(LocRC *loc, int *nloc, int ru, int rv) {
    int r = (ru <= rv) ? ru : rv, c = (ru <= rv) ? rv : ru;
    for (int i = 0; i < *nloc; i++) {
        if (loc[i].r == r && loc[i].c == c) { loc[i].val++; return; }
    }
    loc[*nloc] = (LocRC){r, c, 1};
    (*nloc)++;
}

int main(int argc, char **argv) {
    const char *in_m8 = (argc > 1) ? argv[1] : "flags_bip_m8.bin";
    const char *out_s2s4 = (argc > 2) ? argv[2] : "m8_bip_s2s4.bin";
    for (int n = 0; n <= 8; n++) pair_cnt[n] = n * (n - 1) / 2;
    double t0 = (double)clock() / CLOCKS_PER_SEC;

    FILE *f8 = fopen(in_m8, "rb");
    if (!f8) { perror("flags_bip_m8.bin"); return 1; }
    fseek(f8, 0, SEEK_END); size_t N8 = (size_t)ftell(f8) / sizeof(BipFlag); fseek(f8, 0, SEEK_SET);
    BipFlag *flags8 = (BipFlag *)malloc(N8 * sizeof(BipFlag));
    if (fread(flags8, sizeof(BipFlag), N8, f8) != N8) return 1;
    fclose(f8);
    printf("Loaded N8=%zu flags. Building 6 exact (s=2,l=5) + (s=4,l=6) PSD blocks...\n", N8);
    fflush(stdout);

    SFMap maps[6]; EntVec vecs[6];
    for (int b = 0; b < 6; b++) { sfm_init(&maps[b], 1 << 12); vecs[b] = (EntVec){NULL, 0, 0}; }

    /* Precompute the 10 complementary 3+3 splits of 6 elements and 3 complementary 2+2 splits of 4 elements */
    int splits6[10][2][3], ns6 = 0;
    for (int a = 1; a < 6; a++) for (int b = a + 1; b < 6; b++) {
        splits6[ns6][0][0] = 0; splits6[ns6][0][1] = a; splits6[ns6][0][2] = b;
        int k = 0;
        for (int x = 1; x < 6; x++) if (x != a && x != b) splits6[ns6][1][k++] = x;
        ns6++;
    }
    int splits4[3][2][2] = {{{0,1},{2,3}}, {{0,2},{1,3}}, {{0,3},{1,2}}};
    /* All 24 perms of 4 elements (for (4,0) Aut) and 6 perms of 3 elements (for (3,1) Aut) */
    int perms4[24][4], np4 = 0;
    { int p[4]={0,1,2,3};
      while(1){ for(int i=0;i<4;i++) perms4[np4][i]=p[i]; np4++;
        int i=2; while(i>=0&&p[i]>p[i+1]) i--; if(i<0) break;
        int j=3; while(p[j]<p[i]) j--; int t=p[i];p[i]=p[j];p[j]=t;
        for(int l=i+1,r=3;l<r;l++,r--){t=p[l];p[l]=p[r];p[r]=t;} } }

    LocRC loc[6][4096];
    int nloc[6];

    for (size_t fi = 0; fi < N8; fi++) {
        if (fi % 50000 == 0 && fi > 0) {
            printf("  s2s4 progress %zu/%zu (%.1fs)\n", fi, N8, (double)clock()/CLOCKS_PER_SEC - t0);
            fflush(stdout);
        }
        const BipFlag *F = &flags8[fi];
        int n0 = F->n0, n1 = F->n1;
        for (int b = 0; b < 6; b++) nloc[b] = 0;

        /* --- BLOCK 0: s=2, l=5, type (2, 0) --- */
        for (int cA = 0; cA < 2; cA++) {
            int nA = (cA == 0) ? n0 : n1;
            int offA = (cA == 0) ? 0 : n0;
            if (nA < 2) continue;
            for (int i1 = 0; i1 < nA; i1++) for (int i2 = i1 + 1; i2 < nA; i2++) {
                int g1 = offA + i1, g2 = offA + i2;
                int rem[6], kr = 0;
                for (int v = 0; v < 8; v++) if (v != g1 && v != g2) rem[kr++] = v;
                for (int sw2 = 0; sw2 < 2; sw2++) {
                    int S[2] = { sw2 ? g2 : g1, sw2 ? g1 : g2 };
                    for (int mir = 0; mir < 2; mir++) {
                        for (int sp = 0; sp < 10; sp++) {
                            int U[3] = { rem[splits6[sp][0][0]], rem[splits6[sp][0][1]], rem[splits6[sp][0][2]] };
                            int W[3] = { rem[splits6[sp][1][0]], rem[splits6[sp][1][1]], rem[splits6[sp][1][2]] };
                            SFKey ku = make_sf_key(F, cA, mir, 2, S, 3, U);
                            SFKey kw = make_sf_key(F, cA, mir, 2, S, 3, W);
                            int ru = sfm_get_or_add(&maps[0], &ku), rw = sfm_get_or_add(&maps[0], &kw);
                            add_loc(loc[0], &nloc[0], ru, rw);
                        }
                    }
                }
            }
        }

        /* --- BLOCK 1: s=2, l=5, type (1, 1) --- */
        if (n0 >= 1 && n1 >= 1) {
            for (int i = 0; i < n0; i++) for (int j = 0; j < n1; j++) {
                int g0 = i, g1 = n0 + j;
                int rem[6], kr = 0;
                for (int v = 0; v < 8; v++) if (v != g0 && v != g1) rem[kr++] = v;
                for (int cA = 0; cA < 2; cA++) {
                    int S[2] = { (cA == 0) ? g0 : g1, (cA == 0) ? g1 : g0 };
                    for (int mir = 0; mir < 2; mir++) {
                        for (int sp = 0; sp < 10; sp++) {
                            int U[3] = { rem[splits6[sp][0][0]], rem[splits6[sp][0][1]], rem[splits6[sp][0][2]] };
                            int W[3] = { rem[splits6[sp][1][0]], rem[splits6[sp][1][1]], rem[splits6[sp][1][2]] };
                            SFKey ku = make_sf_key(F, cA, mir, 2, S, 3, U);
                            SFKey kw = make_sf_key(F, cA, mir, 2, S, 3, W);
                            int ru = sfm_get_or_add(&maps[1], &ku), rw = sfm_get_or_add(&maps[1], &kw);
                            add_loc(loc[1], &nloc[1], ru, rw);
                        }
                    }
                }
            }
        }

        /* --- BLOCK 2: s=4, l=6, type (4, 0) --- */
        /* Note: (4,0) is invariant under S_4 (24 perms). Wait: to stay super fast, we loop over unordered 4-sets
         * and ALL 24 perms + 2 mir! (At most 2 4-sets in (4,4), 5 in (5,3) -> tiny!) */
        for (int cA = 0; cA < 2; cA++) {
            int nA = (cA == 0) ? n0 : n1, offA = (cA == 0) ? 0 : n0;
            if (nA < 4) continue;
            for (int a = 0; a < nA; a++) for (int b = a+1; b < nA; b++)
            for (int c = b+1; c < nA; c++) for (int d = c+1; d < nA; d++) {
                int base[4] = {offA+a, offA+b, offA+c, offA+d};
                int rem[4], kr = 0;
                for (int v = 0; v < 8; v++) if (v!=base[0] && v!=base[1] && v!=base[2] && v!=base[3]) rem[kr++] = v;
                for (int pi = 0; pi < 24; pi++) {
                    int S[4] = {base[perms4[pi][0]], base[perms4[pi][1]], base[perms4[pi][2]], base[perms4[pi][3]]};
                    for (int mir = 0; mir < 2; mir++) {
                        int kpair[6];
                        int pairs[6][2] = {{0,1},{2,3},{0,2},{1,3},{0,3},{1,2}};
                        for (int q = 0; q < 6; q++) {
                            int U[2] = {rem[pairs[q][0]], rem[pairs[q][1]]};
                            SFKey ku = make_sf_key(F, cA, mir, 4, S, 2, U);
                            kpair[q] = sfm_get_or_add(&maps[2], &ku);
                        }
                        add_loc(loc[2], &nloc[2], kpair[0], kpair[1]);
                        add_loc(loc[2], &nloc[2], kpair[2], kpair[3]);
                        add_loc(loc[2], &nloc[2], kpair[4], kpair[5]);
                    }
                }
            }
        }

        /* --- BLOCK 3: s=4, l=6, type (3, 1) --- */
        /* Notice in K_{3,1}, the single vertex b0 in part B has a FIXED cyclic rotation (0, 1, 2) of the 3 vertices of A!
         * So Aut(K_{3,1}) has size ONLY 3 (cyclic shifts of A) * 2 (mir) = 6 (NOT 12 — reversing A without mir changes orientation!) */
        for (int cA = 0; cA < 2; cA++) {
            int nA = (cA == 0) ? n0 : n1, nB = (cA == 0) ? n1 : n0;
            int offA = (cA == 0) ? 0 : n0, offB = (cA == 0) ? n0 : 0;
            if (nA < 3 || nB < 1) continue;
            for (int a = 0; a < nA; a++) for (int b = a+1; b < nA; b++) for (int c = b+1; c < nA; c++) {
                for (int j = 0; j < nB; j++) {
                    /* Extract cyclic order of {a, b, c} around j! */
                    const uint8_t *rj = (cA == 0) ? F->rots1[j] : F->rots0[j];
                    int cyc[3], kc = 0;
                    for (int t = 0; t < nA; t++) {
                        int oa = rj[t];
                        if (oa == a || oa == b || oa == c) cyc[kc++] = offA + oa;
                    }
                    int gj = offB + j;
                    int rem[4], kr = 0;
                    for (int v = 0; v < 8; v++) if (v!=cyc[0] && v!=cyc[1] && v!=cyc[2] && v!=gj) rem[kr++] = v;
                    for (int mir = 0; mir < 2; mir++) {
                        int oc[3] = { cyc[0], mir ? cyc[2] : cyc[1], mir ? cyc[1] : cyc[2] };
                        for (int sh = 0; sh < 3; sh++) {
                            int S[4] = { oc[sh], oc[(sh+1)%3], oc[(sh+2)%3], gj };
                            int kpair[6];
                            int pairs[6][2] = {{0,1},{2,3},{0,2},{1,3},{0,3},{1,2}};
                            for (int q = 0; q < 6; q++) {
                                int U[2] = {rem[pairs[q][0]], rem[pairs[q][1]]};
                                SFKey ku = make_sf_key(F, cA, mir, 4, S, 2, U);
                                kpair[q] = sfm_get_or_add(&maps[3], &ku);
                            }
                            add_loc(loc[3], &nloc[3], kpair[0], kpair[1]);
                            add_loc(loc[3], &nloc[3], kpair[2], kpair[3]);
                            add_loc(loc[3], &nloc[3], kpair[4], kpair[5]);
                        }
                    }
                }
            }
        }

        /* --- BLOCKS 4 & 5: s=4, l=6, types (2, 2; cr=0) and (2, 2; cr=1) --- */
        if (n0 >= 2 && n1 >= 2) {
            for (int i1 = 0; i1 < n0; i1++) for (int i2 = i1+1; i2 < n0; i2++) {
                for (int j1 = 0; j1 < n1; j1++) for (int j2 = j1+1; j2 < n1; j2++) {
                    int cr = (int)((F->chi4 >> c4_bit(i1, i2, j1, j2, n0, n1)) & 1ULL);
                    int blk = 4 + cr;
                    int g0a = i1, g0b = i2, g1a = n0 + j1, g1b = n0 + j2;
                    int rem[4], kr = 0;
                    for (int v = 0; v < 8; v++) if (v!=g0a && v!=g0b && v!=g1a && v!=g1b) rem[kr++] = v;
                    for (int cA = 0; cA < 2; cA++) {
                        int A0 = (cA==0) ? g0a : g1a, A1 = (cA==0) ? g0b : g1b;
                        int B0 = (cA==0) ? g1a : g0a, B1 = (cA==0) ? g1b : g0b;
                        for (int mir = 0; mir < 2; mir++) {
                            for (int sa = 0; sa < 2; sa++) for (int sb = 0; sb < 2; sb++) {
                                int S[4] = { sa ? A1 : A0, sa ? A0 : A1, sb ? B1 : B0, sb ? B0 : B1 };
                                int kpair[6];
                                int pairs[6][2] = {{0,1},{2,3},{0,2},{1,3},{0,3},{1,2}};
                                for (int q = 0; q < 6; q++) {
                                    int U[2] = {rem[pairs[q][0]], rem[pairs[q][1]]};
                                    SFKey ku = make_sf_key(F, cA, mir, 4, S, 2, U);
                                    kpair[q] = sfm_get_or_add(&maps[blk], &ku);
                                }
                                add_loc(loc[blk], &nloc[blk], kpair[0], kpair[1]);
                                add_loc(loc[blk], &nloc[blk], kpair[2], kpair[3]);
                                add_loc(loc[blk], &nloc[blk], kpair[4], kpair[5]);
                            }
                        }
                    }
                }
            }
        }

        for (int b = 0; b < 6; b++) {
            for (int li = 0; li < nloc[b]; li++) {
                ev_push(&vecs[b], (Entry){(int32_t)fi, (int16_t)loc[b][li].r, (int16_t)loc[b][li].c, loc[b][li].val});
            }
        }
    }

    FILE *fb = fopen(out_s2s4, "wb");
    uint32_t n8_u = (uint32_t)N8, nt_u = 6;
    fwrite(&n8_u, 4, 1, fb); fwrite(&nt_u, 4, 1, fb);
    const char *names[6] = {"s2(2,0)", "s2(1,1)", "s4(4,0)", "s4(3,1)", "s4(2,2;0)", "s4(2,2;1)"};
    uint32_t norms[6] = {280, 280, 210, 210, 210, 210};
    size_t tot_nnz = 0;
    for (int b = 0; b < 6; b++) {
        uint32_t kf = (uint32_t)maps[b].size, nnz = (uint32_t)vecs[b].len;
        fwrite(&kf, 4, 1, fb); fwrite(&nnz, 4, 1, fb); fwrite(&norms[b], 4, 1, fb);
        fwrite(vecs[b].arr, sizeof(Entry), nnz, fb);
        tot_nnz += nnz;
        printf("  blk %d (%s): kf=%4u, nnz=%9u\n", b, names[b], kf, nnz);
    }
    fclose(fb);
    printf("DONE! Built 6 s=2,4 blocks, total nnz=%zu (%.1f MB) in %.1fs.\n",
           tot_nnz, tot_nnz * 12.0 / 1e6, (double)clock()/CLOCKS_PER_SEC - t0);
    return 0;
}
