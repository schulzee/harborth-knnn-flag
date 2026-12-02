/* Build the 4 genuine m=7 PSD Cauchy-Schwarz blocks in C (-O3) for all N7 flags in flags_m7.bin:
 *   Block 0: (s=1, l=4), type (1,0,0)
 *   Block 1: (s=3, l=5), type (3,0,0)
 *   Block 2: (s=3, l=5), type (2,1,0)
 *   Block 3: (s=3, l=5), type (1,1,1)
 * Outputs sparse exact integer counts + Aut(sigma) permutations to m7_tier2_blocks.bin!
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
    uint64_t chi4;
} Flag;

typedef struct {
    uint8_t b[32]; /* compact canonical key for l <= 5 sigma-flag (max bytes: 5 + 5*4 + 1 = 26 <= 32) */
} SFKey;

static int tuple4_id_7[7][7][7][7];
static int tuple4_id_5[5][5][5][5];
static int tuple4_id_4[4][4][4][4];

static void init_t4(void) {
    int id = 0;
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++)
        tuple4_id_7[a][b][c][d] = id++;
    id = 0;
    for (int a=0;a<5;a++) for (int b=a+1;b<5;b++) for (int c=b+1;c<5;c++) for (int d=c+1;d<5;d++)
        tuple4_id_5[a][b][c][d] = id++;
    tuple4_id_4[0][1][2][3] = 0;
}

static inline int get_t4_7(int a, int b, int c, int d) {
    int x[4] = {a,b,c,d};
    if (x[0]>x[1]) { int t=x[0];x[0]=x[1];x[1]=t; }
    if (x[2]>x[3]) { int t=x[2];x[2]=x[3];x[3]=t; }
    if (x[0]>x[2]) { int t=x[0];x[0]=x[2];x[2]=t; }
    if (x[1]>x[3]) { int t=x[1];x[1]=x[3];x[3]=t; }
    if (x[1]>x[2]) { int t=x[1];x[1]=x[2];x[2]=t; }
    return tuple4_id_7[x[0]][x[1]][x[2]][x[3]];
}

/* Build canonical SFKey for a sigma-flag of size l (4 or 5) with vertices 0..s-1 fixed,
 * extracted from F7 via vertex list `vs[0..l-1]`, color map `cp[old_c] -> new_c`, mirror `mir`.
 * Only permutes free vertices s..l-1 (sorting by color, and trying all perms within same color)!
 */
static SFKey make_sf_key(const Flag *F7, int s, int l, const int *vs, const int cp[3], int mir) {
    int nfree = l - s;
    /* perms of 0..nfree-1 (nfree <= 3 -> at most 6 perms) */
    static const int p2[2][2] = {{0,1},{1,0}};
    static const int p3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    int np = (nfree == 2) ? 2 : 6;

    SFKey best;
    int has_best = 0;
    int in_sub[7] = {0};
    for (int i=0;i<l;i++) in_sub[vs[i]] = 1;

    for (int pi = 0; pi < np; pi++) {
        int perm[5];
        for (int i=0;i<s;i++) perm[i] = vs[i];
        if (nfree == 2) {
            perm[s] = vs[s + p2[pi][0]];
            perm[s+1] = vs[s + p2[pi][1]];
        } else {
            perm[s] = vs[s + p3[pi][0]];
            perm[s+1] = vs[s + p3[pi][1]];
            perm[s+2] = vs[s + p3[pi][2]];
        }
        /* Require free vertices to be sorted by new color */
        int ok_c = 1;
        for (int i=s; i<l-1; i++) if (cp[F7->cols[perm[i]]] > cp[F7->cols[perm[i+1]]]) { ok_c = 0; break; }
        if (!ok_c) continue;

        int inv[7];
        for (int i=0;i<7;i++) inv[i] = -1;
        for (int nv=0;nv<l;nv++) inv[perm[nv]] = nv;

        SFKey cand;
        memset(&cand, 0, sizeof(cand));
        int pos = 0;
        for (int nv=0;nv<l;nv++) cand.b[pos++] = (uint8_t)cp[F7->cols[perm[nv]]];
        for (int nv=0;nv<l;nv++) {
            int ov = perm[nv];
            int d = F7->deg[ov];
            uint8_t tmp[5];
            int nd = 0, minv = 99, mini = 0;
            for (int j=0;j<d;j++) {
                int u = mir ? F7->rots[ov][d-1-j] : F7->rots[ov][j];
                if (in_sub[u]) {
                    uint8_t nu = (uint8_t)inv[u];
                    tmp[nd] = nu;
                    if (nu < minv) { minv = nu; mini = nd; }
                    nd++;
                }
            }
            cand.b[pos++] = (uint8_t)nd;
            for (int j=0;j<nd;j++) cand.b[pos++] = tmp[(mini + j) % nd];
        }
        /* chi4 bits on {0..l-1} */
        uint8_t c4m = 0;
        int bit = 0;
        for (int a=0;a<l;a++) for (int b=a+1;b<l;b++) for (int c=b+1;c<l;c++) for (int d=c+1;d<l;d++) {
            if ((F7->chi4 >> get_t4_7(perm[a], perm[b], perm[c], perm[d])) & 1ULL)
                c4m |= (1U << bit);
            bit++;
        }
        cand.b[pos++] = c4m;

        if (!has_best || memcmp(cand.b, best.b, 32) < 0) {
            best = cand; has_best = 1;
        }
    }
    return best;
}

typedef struct {
    SFKey keys[2048];
    int n;
} SFTable;

static int sf_get_or_add(SFTable *t, const SFKey *k) {
    for (int i=0;i<t->n;i++) if (memcmp(t->keys[i].b, k->b, 32) == 0) return i;
    int id = t->n++;
    t->keys[id] = *k;
    return id;
}

/* Sparse COO accumulator for one block */
typedef struct {
    int32_t fi;
    int16_t r;
    int16_t c;
    int32_t val;
} Entry;

typedef struct {
    Entry *data;
    size_t len, cap;
} EntryVec;

static void ev_push(EntryVec *v, int32_t fi, int16_t r, int16_t c, int32_t val) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 65536;
        v->data = (Entry *)realloc(v->data, v->cap * sizeof(Entry));
    }
    v->data[v->len].fi = fi;
    v->data[v->len].r = r;
    v->data[v->len].c = c;
    v->data[v->len].val = val;
    v->len++;
}

static const int cperms[6][3] = {
    {0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}
};

/* Helper: accumulate (ia, ib) for current flag into small local hash/array and flush */
typedef struct { int16_t r, c; int32_t v; } PairAcc;

static void add_pair(PairAcc *acc, int *na, int ia, int ib) {
    if (ia > ib) { int t=ia; ia=ib; ib=t; }
    for (int i=0; i<*na; i++) {
        if (acc[i].r == ia && acc[i].c == ib) { acc[i].v++; return; }
    }
    acc[*na].r = (int16_t)ia; acc[*na].c = (int16_t)ib; acc[*na].v = 1;
    (*na)++;
}

int main(int argc, char **argv) {
    const char *in_path = (argc > 1) ? argv[1] : "flags_m7.bin";
    const char *out_path = (argc > 2) ? argv[2] : "m7_tier2_blocks.bin";
    init_t4();
    FILE *fin = fopen(in_path, "rb");
    if (!fin) { fprintf(stderr, "No %s\n", in_path); return 1; }
    fseek(fin, 0, SEEK_END);
    size_t N7 = ftell(fin) / sizeof(Flag);
    fseek(fin, 0, SEEK_SET);
    Flag *flags = (Flag *)malloc(N7 * sizeof(Flag));
    fread(flags, sizeof(Flag), N7, fin);
    fclose(fin);
    printf("Loaded N7=%zu m=7 flags. Building 4 Tier-2 PSD blocks...\n", N7); fflush(stdout);

    SFTable tbl[4];
    memset(tbl, 0, sizeof(tbl));
    EntryVec vecs[4];
    memset(vecs, 0, sizeof(vecs));

    /* Precompute 3-subsets of 0..6 (35 of them) and 2-splits of 4 remaining vertices (3 unordered splits) */
    int sub3[35][3], rem4[35][4], nsub3 = 0;
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) {
        sub3[nsub3][0]=a; sub3[nsub3][1]=b; sub3[nsub3][2]=c;
        int r=0;
        for (int v=0;v<7;v++) if (v!=a && v!=b && v!=c) rem4[nsub3][r++]=v;
        nsub3++;
    }
    static const int spl2[3][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2}};
    static const int p3_6[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    /* For s=1, l=4: 10 unordered splits of 6 remaining vertices into {3, 3} */
    int spl3[10][6], nspl3 = 0;
    for (int b=1;b<6;b++) for (int c=b+1;c<6;c++) {
        spl3[nspl3][0]=0; spl3[nspl3][1]=b; spl3[nspl3][2]=c;
        int r=3;
        for (int x=1;x<6;x++) if (x!=b && x!=c) spl3[nspl3][r++]=x;
        nspl3++;
    }

    clock_t t0 = clock();
    PairAcc acc[4][2048];
    for (size_t fi = 0; fi < N7; fi++) {
        const Flag *F = &flags[fi];
        int na[4] = {0, 0, 0, 0};

        /* --- Block 0: (s=1, l=4), type (1,0,0) --- */
        /* Average over all v0 in 0..6, all 2 color perms sending cols[v0]->0, both mirrors, all 10 splits of rem6 */
        for (int v0 = 0; v0 < 7; v0++) {
            int rem6[6], nr=0;
            for (int v=0;v<7;v++) if (v!=v0) rem6[nr++]=v;
            int c0 = F->cols[v0];
            for (int cpi=0; cpi<6; cpi++) {
                if (cperms[cpi][c0] != 0) continue;
                for (int mir=0; mir<2; mir++) {
                    for (int si=0; si<10; si++) {
                        int vsA[4] = {v0, rem6[spl3[si][0]], rem6[spl3[si][1]], rem6[spl3[si][2]]};
                        int vsB[4] = {v0, rem6[spl3[si][3]], rem6[spl3[si][4]], rem6[spl3[si][5]]};
                        SFKey kA = make_sf_key(F, 1, 4, vsA, cperms[cpi], mir);
                        SFKey kB = make_sf_key(F, 1, 4, vsB, cperms[cpi], mir);
                        int iA = sf_get_or_add(&tbl[0], &kA);
                        int iB = sf_get_or_add(&tbl[0], &kB);
                        add_pair(acc[0], &na[0], iA, iB);
                    }
                }
            }
        }

        /* --- Blocks 1, 2, 3: (s=3, l=5), types (3,0,0), (2,1,0), (1,1,1) --- */
        for (int ti = 0; ti < 35; ti++) {
            int u0=sub3[ti][0], u1=sub3[ti][1], u2=sub3[ti][2];
            int c0=F->cols[u0], c1=F->cols[u1], c2=F->cols[u2];
            int btype;
            if (c0==c1 && c1==c2) btype = 1;       /* (3,0,0) */
            else if (c0!=c1 && c1!=c2 && c0!=c2) btype = 3; /* (1,1,1) */
            else btype = 2;                         /* (2,1,0) */

            for (int cpi=0; cpi<6; cpi++) {
                const int *cp = cperms[cpi];
                for (int pi=0; pi<6; pi++) {
                    int s0 = sub3[ti][p3_6[pi][0]];
                    int s1 = sub3[ti][p3_6[pi][1]];
                    int s2 = sub3[ti][p3_6[pi][2]];
                    int nc0 = cp[F->cols[s0]], nc1 = cp[F->cols[s1]], nc2 = cp[F->cols[s2]];
                    if (btype == 1 && !(nc0==0 && nc1==0 && nc2==0)) continue;
                    if (btype == 2 && !(nc0==0 && nc1==0 && nc2==1)) continue;
                    if (btype == 3 && !(nc0==0 && nc1==1 && nc2==2)) continue;
                    for (int mir=0; mir<2; mir++) {
                        for (int si=0; si<3; si++) {
                            int vsA[5] = {s0, s1, s2, rem4[ti][spl2[si][0]], rem4[ti][spl2[si][1]]};
                            int vsB[5] = {s0, s1, s2, rem4[ti][spl2[si][2]], rem4[ti][spl2[si][3]]};
                            SFKey kA = make_sf_key(F, 3, 5, vsA, cp, mir);
                            SFKey kB = make_sf_key(F, 3, 5, vsB, cp, mir);
                            int iA = sf_get_or_add(&tbl[btype], &kA);
                            int iB = sf_get_or_add(&tbl[btype], &kB);
                            add_pair(acc[btype], &na[btype], iA, iB);
                        }
                    }
                }
            }
        }

        for (int b=0; b<4; b++) {
            for (int j=0; j<na[b]; j++) {
                ev_push(&vecs[b], (int32_t)fi, acc[b][j].r, acc[b][j].c, acc[b][j].v);
            }
        }
        if ((fi + 1) % 25000 == 0) {
            printf("  processed %zu/%zu (%.1fs) | k=[%d,%d,%d,%d] | nnz=[%zu,%zu,%zu,%zu]\n",
                   fi+1, N7, (double)(clock()-t0)/CLOCKS_PER_SEC,
                   tbl[0].n, tbl[1].n, tbl[2].n, tbl[3].n,
                   vecs[0].len, vecs[1].len, vecs[2].len, vecs[3].len);
            fflush(stdout);
        }
    }

    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("Finished in %.2fs!\n", dt);
    const char *names[4] = {"s1_l4_(1,0,0)", "s3_l5_(3,0,0)", "s3_l5_(2,1,0)", "s3_l5_(1,1,1)"};
    /* Normalizations:
     * Block 0 (s=1, l=4): 7 * 2 * 2 * 10 = 280 unordered splits (total symmetric weight = 560? Use exact 280!)
     * Block 1..3 (s=3, l=5): 35 * 6 * 6 * 2 * 3 = ... Wait: each block has fixed denominator = (# total (sub3, cp, pi, mir, si))!
     * Actually in flag algebra, normalization only scales the PSD matrix by a positive constant, which is absorbed into Z >= 0!
     * Still, dividing by exact norm keeps entries O(1) for numerical conditioning:
     *   Block 0: 7 * 2 * 2 * 10 = 280
     *   Block 1: 35 * 24 * 3 = 2520
     *   Block 2: 35 * 4 * 3 = 420
     *   Block 3: 35 * 12 * 3 = 1260
     */
    const int norms[4] = {280, 2520, 420, 1260};
    FILE *fout = fopen(out_path, "wb");
    if (!fout) { fprintf(stderr, "Cannot open %s\n", out_path); return 1; }
    uint32_t hdr[2] = {(uint32_t)N7, 4};
    fwrite(hdr, sizeof(uint32_t), 2, fout);
    for (int b=0; b<4; b++) {
        printf("  Block %d (%s): k=%d, nnz=%zu, norm=%d\n", b, names[b], tbl[b].n, vecs[b].len, norms[b]);
        uint32_t bh[3] = {(uint32_t)tbl[b].n, (uint32_t)vecs[b].len, (uint32_t)norms[b]};
        fwrite(bh, sizeof(uint32_t), 3, fout);
        fwrite(tbl[b].keys, sizeof(SFKey), tbl[b].n, fout);
        fwrite(vecs[b].data, sizeof(Entry), vecs[b].len, fout);
        free(vecs[b].data);
    }
    fclose(fout);
    free(flags);
    printf("Saved m7_tier2_blocks.bin!\n");
    return 0;
}
