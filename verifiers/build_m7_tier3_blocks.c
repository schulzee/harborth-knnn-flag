/* Build ALL 23 m=7 Tier-3 (s=5, l=6) Cauchy-Schwarz PSD blocks in C (-O3) across ALL N7=164,909 flags!
 * Outputs compact sparse binary file m7_tier3_blocks.bin (~80-150 MB):
 *   Header: uint32 N7, uint32 n_types
 *   For each type t = 0..n_types-1:
 *     uint32 nf, uint32 nnz, uint32 norm (30240)
 *     Key5 type_key (32 bytes)
 *     Key6 fkeys[nf] (nf * 48 bytes)
 *     Entry entries[nnz] (nnz * 12 bytes: int32 fi, int16 r, int16 c, int32 val; with r <= c)
 * Convention: for each flag fi and entry (r <= c, val):
 *   M[r,r] += val / 30240.0 (if r == c)
 *   M[r,c] += 0.5 * val / 30240.0, M[c,r] += 0.5 * val / 30240.0 (if r < c)
 *   Equivalently, for symmetric Z or rank-1 v*v^T: <Z, M> = sum (val / 30240.0) * Z[r,c]!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef struct { int V; uint8_t cols[7], deg[7], rots[7][7]; uint64_t chi4; } Flag;
typedef struct { uint8_t b[32]; } Key5;
typedef struct { uint8_t b[48]; } Key6;

static int t4_7[7][7][7][7];
static int perms[6][120][5];
static int nperms[6] = {1, 1, 2, 6, 24, 120};
static const int cperms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

static void init_tables(void) {
    int id = 0;
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++)
        t4_7[a][b][c][d] = id++;
    for (int k=1;k<=5;k++) {
        int p[5]; for (int i=0;i<k;i++) p[i]=i;
        int cnt=0;
        while (1) {
            for (int i=0;i<k;i++) perms[k][cnt][i]=p[i];
            cnt++;
            int i=k-2; while (i>=0 && p[i]>p[i+1]) i--;
            if (i<0) break;
            int j=k-1; while (p[j]<p[i]) j--;
            int t=p[i];p[i]=p[j];p[j]=t;
            for (int l=i+1,r=k-1;l<r;l++,r--) { t=p[l];p[l]=p[r];p[r]=t; }
        }
    }
}

static inline int get_t4(int a,int b,int c,int d){
    int x[4]={a,b,c,d};
    if(x[0]>x[1]){int t=x[0];x[0]=x[1];x[1]=t;} if(x[2]>x[3]){int t=x[2];x[2]=x[3];x[3]=t;}
    if(x[0]>x[2]){int t=x[0];x[0]=x[2];x[2]=t;} if(x[1]>x[3]){int t=x[1];x[1]=x[3];x[3]=t;}
    if(x[1]>x[2]){int t=x[1];x[1]=x[2];x[2]=t;} return t4_7[x[0]][x[1]][x[2]][x[3]];
}

static inline Key5 make_labeled_key5(const Flag *F, const int vs[5], const int cp[3], int mir) {
    int in5[7] = {0}, inv[7] = {-1,-1,-1,-1,-1,-1,-1};
    for (int i=0;i<5;i++) { in5[vs[i]] = 1; inv[vs[i]] = i; }
    Key5 k; memset(&k, 0, sizeof(k));
    int pos = 0;
    for (int i=0;i<5;i++) k.b[pos++] = (uint8_t)cp[F->cols[vs[i]]];
    for (int i=0;i<5;i++) {
        int ov = vs[i], d = F->deg[ov], nd = 0, minv = 99, mini = 0;
        uint8_t tmp[5];
        for (int j=0;j<d;j++) {
            int u = mir ? F->rots[ov][d-1-j] : F->rots[ov][j];
            if (in5[u]) { uint8_t nu = (uint8_t)inv[u]; tmp[nd] = nu; if (nu < minv) { minv = nu; mini = nd; } nd++; }
        }
        k.b[pos++] = (uint8_t)nd;
        for (int j=0;j<nd;j++) k.b[pos++] = tmp[(mini + j) % nd];
    }
    uint8_t c4 = 0; int bit = 0;
    for (int a=0;a<5;a++) for (int b=a+1;b<5;b++) for (int c=b+1;c<5;c++) for (int d=c+1;d<5;d++) {
        if ((F->chi4 >> get_t4(vs[a],vs[b],vs[c],vs[d])) & 1ULL) c4 |= (1U << bit);
        bit++;
    }
    k.b[pos++] = c4;
    return k;
}

static inline Key6 make_labeled_key6(const Flag *F, const int vs[5], int u_free, const int cp[3], int mir) {
    int v6[6] = {vs[0], vs[1], vs[2], vs[3], vs[4], u_free};
    int in6[7] = {0}, inv[7] = {-1,-1,-1,-1,-1,-1,-1};
    for (int i=0;i<6;i++) { in6[v6[i]] = 1; inv[v6[i]] = i; }
    Key6 k; memset(&k, 0, sizeof(k));
    int pos = 0;
    for (int i=0;i<6;i++) k.b[pos++] = (uint8_t)cp[F->cols[v6[i]]];
    for (int i=0;i<6;i++) {
        int ov = v6[i], d = F->deg[ov], nd = 0, minv = 99, mini = 0;
        uint8_t tmp[6];
        for (int j=0;j<d;j++) {
            int u = mir ? F->rots[ov][d-1-j] : F->rots[ov][j];
            if (in6[u]) { uint8_t nu = (uint8_t)inv[u]; tmp[nd] = nu; if (nu < minv) { minv = nu; mini = nd; } nd++; }
        }
        k.b[pos++] = (uint8_t)nd;
        for (int j=0;j<nd;j++) k.b[pos++] = tmp[(mini + j) % nd];
    }
    uint16_t c4 = 0; int bit = 0;
    for (int a=0;a<6;a++) for (int b=a+1;b<6;b++) for (int c=b+1;c<6;c++) for (int d=c+1;d<6;d++) {
        if ((F->chi4 >> get_t4(v6[a],v6[b],v6[c],v6[d])) & 1ULL) c4 |= (1U << bit);
        bit++;
    }
    k.b[pos++] = (uint8_t)(c4 & 0xFF);
    k.b[pos++] = (uint8_t)((c4 >> 8) & 0xFF);
    return k;
}

/* Fast color-grouped canonicalizer for 5-subset sub[5]: also returns all matching (vs, cp_idx, mir)! */
typedef struct { int vs[5]; int cpi; int mir; } Emb5;

static Key5 canon_and_embs(const Flag *F, const int sub[5], Emb5 *embs, int *n_embs) {
    int cnt[3]={0,0,0}, byc[3][5];
    for (int i=0;i<5;i++) { int c = F->cols[sub[i]]; byc[c][cnt[c]++] = sub[i]; }
    int sc[3]={cnt[0],cnt[1],cnt[2]};
    if(sc[0]<sc[1]){int t=sc[0];sc[0]=sc[1];sc[1]=t;}
    if(sc[1]<sc[2]){int t=sc[1];sc[1]=sc[2];sc[2]=t;}
    if(sc[0]<sc[1]){int t=sc[0];sc[0]=sc[1];sc[1]=t;}

    Key5 best; int has = 0;
    *n_embs = 0;
    for (int cpi=0;cpi<6;cpi++) {
        const int *cp = cperms[cpi];
        /* old color oc maps to new color cp[oc]; find inverse inv_cp[new_c] = old_c */
        int icp[3]; for (int c=0;c<3;c++) icp[cp[c]] = c;
        if (cnt[icp[0]]!=sc[0] || cnt[icp[1]]!=sc[1] || cnt[icp[2]]!=sc[2]) continue;
        int n0=sc[0], n1=sc[1], n2=sc[2];
        int oc0=icp[0], oc1=icp[1], oc2=icp[2];
        for (int i0=0;i0<nperms[n0];i0++)
        for (int i1=0;i1<nperms[n1];i1++)
        for (int i2=0;i2<nperms[n2];i2++) {
            int vs[5], pos=0;
            for (int k=0;k<n0;k++) vs[pos++]=byc[oc0][perms[n0][i0][k]];
            for (int k=0;k<n1;k++) vs[pos++]=byc[oc1][perms[n1][i1][k]];
            for (int k=0;k<n2;k++) vs[pos++]=byc[oc2][perms[n2][i2][k]];
            for (int mir=0;mir<2;mir++) {
                Key5 cand = make_labeled_key5(F, vs, cp, mir);
                int cmp = has ? memcmp(cand.b, best.b, 32) : -1;
                if (cmp < 0) {
                    best = cand; has = 1; *n_embs = 0;
                    memcpy(embs[0].vs, vs, sizeof(vs)); embs[0].cpi = cpi; embs[0].mir = mir; *n_embs = 1;
                } else if (cmp == 0) {
                    int idx = (*n_embs)++;
                    memcpy(embs[idx].vs, vs, sizeof(vs)); embs[idx].cpi = cpi; embs[idx].mir = mir;
                }
            }
        }
    }
    return best;
}

/* Open-addressing hash table for Key6 -> f6_id per type */
#define HT_SIZE 2048
typedef struct { Key6 k; int32_t id; uint8_t used; } HTEnt;

typedef struct { int32_t fi; int16_t r; int16_t c; int32_t val; } Entry;

typedef struct {
    Key5 type_key;
    Key6 *fkeys;
    int nf, fcap;
    HTEnt ht[HT_SIZE];
    Entry *entries;
    size_t nnz, ecap;
} TypeBlock;

static TypeBlock types[32];
static int n_types = 0;

static uint64_t hash6(const Key6 *k) {
    uint64_t h = 1469598103934665603ULL;
    for (int i=0;i<48;i++) { h ^= k->b[i]; h *= 1099511628211ULL; }
    return h;
}

static int get_type_id(const Key5 *k) {
    for (int i=0;i<n_types;i++) if (memcmp(types[i].type_key.b, k->b, 32)==0) return i;
    int id = n_types++;
    memset(&types[id], 0, sizeof(TypeBlock));
    types[id].type_key = *k;
    types[id].fcap = 512;
    types[id].fkeys = (Key6*)malloc(types[id].fcap * sizeof(Key6));
    types[id].ecap = 65536;
    types[id].entries = (Entry*)malloc(types[id].ecap * sizeof(Entry));
    return id;
}

static int get_f6_id(int tid, const Key6 *k) {
    TypeBlock *T = &types[tid];
    size_t idx = (size_t)hash6(k) & (HT_SIZE - 1);
    while (T->ht[idx].used) {
        if (memcmp(T->ht[idx].k.b, k->b, 48) == 0) return T->ht[idx].id;
        idx = (idx + 1) & (HT_SIZE - 1);
    }
    if (T->nf == T->fcap) { T->fcap *= 2; T->fkeys = (Key6*)realloc(T->fkeys, T->fcap * sizeof(Key6)); }
    int id = T->nf++;
    T->fkeys[id] = *k;
    T->ht[idx].k = *k; T->ht[idx].id = id; T->ht[idx].used = 1;
    return id;
}

static void push_entry(TypeBlock *T, int32_t fi, int16_t r, int16_t c, int32_t val) {
    if (T->nnz == T->ecap) {
        T->ecap *= 2;
        T->entries = (Entry*)realloc(T->entries, T->ecap * sizeof(Entry));
    }
    T->entries[T->nnz].fi = fi;
    T->entries[T->nnz].r = r;
    T->entries[T->nnz].c = c;
    T->entries[T->nnz].val = val;
    T->nnz++;
}

typedef struct { int16_t r, c; int32_t v; } PairAcc;
static void add_pair(PairAcc *acc, int *na, int r, int c) {
    if (r > c) { int t=r; r=c; c=t; }
    for (int i=0;i<*na;i++) if (acc[i].r == r && acc[i].c == c) { acc[i].v++; return; }
    acc[*na].r = (int16_t)r; acc[*na].c = (int16_t)c; acc[*na].v = 1; (*na)++;
}

int main(int argc, char **argv) {
    const char *in_path = (argc > 1) ? argv[1] : "flags_m7.bin";
    const char *out_path = (argc > 2) ? argv[2] : "m7_tier3_blocks.bin";
    clock_t t0 = clock();
    init_tables();
    FILE *ff = fopen(in_path, "rb");
    if (!ff) { fprintf(stderr, "No %s\n", in_path); return 1; }
    fseek(ff, 0, SEEK_END); uint32_t N7 = (uint32_t)(ftell(ff) / sizeof(Flag)); fseek(ff, 0, SEEK_SET);
    Flag *allF = (Flag*)malloc((size_t)N7 * sizeof(Flag));
    fread(allF, sizeof(Flag), N7, ff);
    fclose(ff);
    printf("Building ALL Tier-3 (s=5, l=6) blocks for N7=%u flags...\n", N7); fflush(stdout);

    Emb5 embs[512];
    PairAcc acc_by_type[32][512];
    int na_by_type[32];

    for (uint32_t fi=0; fi<N7; fi++) {
        const Flag *F = &allF[fi];
        memset(na_by_type, 0, sizeof(na_by_type));
        for (int u1=0;u1<7;u1++) for (int u2=u1+1;u2<7;u2++) {
            int sub[5], sp=0;
            for (int v=0;v<7;v++) if (v!=u1 && v!=u2) sub[sp++]=v;
            int ne = 0;
            Key5 tk = canon_and_embs(F, sub, embs, &ne);
            int tid = get_type_id(&tk);
            for (int e=0;e<ne;e++) {
                Key6 k1 = make_labeled_key6(F, embs[e].vs, u1, cperms[embs[e].cpi], embs[e].mir);
                Key6 k2 = make_labeled_key6(F, embs[e].vs, u2, cperms[embs[e].cpi], embs[e].mir);
                int i1 = get_f6_id(tid, &k1);
                int i2 = get_f6_id(tid, &k2);
                add_pair(acc_by_type[tid], &na_by_type[tid], i1, i2);
            }
        }
        for (int t=0;t<n_types;t++) {
            for (int j=0;j<na_by_type[t];j++)
                push_entry(&types[t], (int32_t)fi, acc_by_type[t][j].r, acc_by_type[t][j].c, acc_by_type[t][j].v);
        }
        if ((fi + 1) % 25000 == 0 || fi + 1 == N7) {
            printf("  processed %u / %u (%.1fs, n_types=%d)\n", fi+1, N7, (double)(clock()-t0)/CLOCKS_PER_SEC, n_types);
            fflush(stdout);
        }
    }

    FILE *fo = fopen(out_path, "wb");
    if (!fo) { fprintf(stderr, "Cannot open %s\n", out_path); return 1; }
    uint32_t nt_u = (uint32_t)n_types;
    fwrite(&N7, 4, 1, fo); fwrite(&nt_u, 4, 1, fo);
    size_t tot_nnz = 0;
    for (int t=0;t<n_types;t++) {
        uint32_t nf_u = (uint32_t)types[t].nf;
        uint32_t nnz_u = (uint32_t)types[t].nnz;
        uint32_t norm_u = 30240;
        fwrite(&nf_u, 4, 1, fo); fwrite(&nnz_u, 4, 1, fo); fwrite(&norm_u, 4, 1, fo);
        fwrite(types[t].type_key.b, 1, 32, fo);
        fwrite(types[t].fkeys, sizeof(Key6), nf_u, fo);
        fwrite(types[t].entries, sizeof(Entry), nnz_u, fo);
        tot_nnz += nnz_u;
        printf("  Type %2d: cols=(%d,%d,%d,%d,%d) nf=%3u nnz=%8u\n", t,
               types[t].type_key.b[0], types[t].type_key.b[1], types[t].type_key.b[2],
               types[t].type_key.b[3], types[t].type_key.b[4], nf_u, nnz_u);
    }
    fclose(fo);
    printf("DONE in %.1fs! Wrote m7_tier3_blocks.bin (n_types=%d, tot_nnz=%zu, ~%.1f MB)\n",
           (double)(clock()-t0)/CLOCKS_PER_SEC, n_types, tot_nnz, (double)(tot_nnz * 12) / (1024.0 * 1024.0));
    return 0;
}
