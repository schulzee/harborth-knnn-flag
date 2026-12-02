/* Compute for every m=7 flag in flags_m7.bin:
 *   - part_id (0..7)
 *   - c22_num (exact integer # crossing C4s out of 35)
 *   - c211_num (exact integer # crossing K211s out of 35)
 *   - sub6_id[7] (exact index 0..682 in m6_flags.txt for each deletion d=0..6)
 *   - zar_num[22] (exact integer numerator over 4*5040 = 20160 for 22 PROVED Zarankiewicz inequalities:
 *                  2 global + 20 rooted s=3 Zarankiewicz inequalities!)
 * Saves everything to m7_tier1_data.bin for instant loading in Python!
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
    uint8_t b[48];
} Key;

static int tuple4_id_6[6][6][6][6];
static int tuple4_id_7[7][7][7][7];
static int perms[7][720][6];
static int nperms[7] = {1, 1, 2, 6, 24, 120, 720};
static const int cperms[6][3] = {
    {0,1,2}, {0,2,1}, {1,0,2}, {1,2,0}, {2,0,1}, {2,1,0}
};

static void init_tables(void) {
    int id = 0;
    for (int a=0;a<6;a++) for (int b=a+1;b<6;b++) for (int c=b+1;c<6;c++) for (int d=c+1;d<6;d++)
        tuple4_id_6[a][b][c][d] = id++;
    id = 0;
    for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++)
        tuple4_id_7[a][b][c][d] = id++;
    for (int k = 1; k <= 6; k++) {
        int p[6]; for (int i=0;i<k;i++) p[i]=i;
        int cnt = 0;
        while (1) {
            for (int i=0;i<k;i++) perms[k][cnt][i] = p[i];
            cnt++;
            int i = k - 2;
            while (i >= 0 && p[i] > p[i+1]) i--;
            if (i < 0) break;
            int j = k - 1;
            while (p[j] < p[i]) j--;
            int t = p[i]; p[i] = p[j]; p[j] = t;
            for (int l=i+1, r=k-1; l<r; l++, r--) { t=p[l]; p[l]=p[r]; p[r]=t; }
        }
    }
}

static inline int get_t4(int V, int a, int b, int c, int d) {
    int x[4] = {a, b, c, d};
    if (x[0]>x[1]) { int t=x[0];x[0]=x[1];x[1]=t; }
    if (x[2]>x[3]) { int t=x[2];x[2]=x[3];x[3]=t; }
    if (x[0]>x[2]) { int t=x[0];x[0]=x[2];x[2]=t; }
    if (x[1]>x[3]) { int t=x[1];x[1]=x[3];x[3]=t; }
    if (x[1]>x[2]) { int t=x[1];x[1]=x[2];x[2]=t; }
    return (V == 6) ? tuple4_id_6[x[0]][x[1]][x[2]][x[3]] : tuple4_id_7[x[0]][x[1]][x[2]][x[3]];
}

static Key canonical_key_6(const Flag *F) {
    int V = 6;
    int cnt[3] = {0,0,0}, byc[3][6];
    for (int v=0;v<6;v++) byc[F->cols[v]][cnt[F->cols[v]]++] = v;
    int scnt[3] = {cnt[0],cnt[1],cnt[2]};
    if (scnt[0]<scnt[1]) { int t=scnt[0];scnt[0]=scnt[1];scnt[1]=t; }
    if (scnt[1]<scnt[2]) { int t=scnt[1];scnt[1]=scnt[2];scnt[2]=t; }
    if (scnt[0]<scnt[1]) { int t=scnt[0];scnt[0]=scnt[1];scnt[1]=t; }
    int c4_tups[15][4], n_c4 = 0;
    if (F->chi4) {
        for (int a=0;a<6;a++) for (int b=a+1;b<6;b++) for (int c=b+1;c<6;c++) for (int d=c+1;d<6;d++)
            if ((F->chi4 >> tuple4_id_6[a][b][c][d]) & 1ULL) {
                c4_tups[n_c4][0]=a; c4_tups[n_c4][1]=b; c4_tups[n_c4][2]=c; c4_tups[n_c4][3]=d; n_c4++;
            }
    }
    Key best; int has_best = 0;
    for (int cpi=0; cpi<6; cpi++) {
        int oc0=cperms[cpi][0], oc1=cperms[cpi][1], oc2=cperms[cpi][2];
        if (cnt[oc0]!=scnt[0] || cnt[oc1]!=scnt[1] || cnt[oc2]!=scnt[2]) continue;
        int n0=scnt[0], n1=scnt[1], n2=scnt[2];
        for (int mir=0; mir<2; mir++)
        for (int i0=0; i0<nperms[n0]; i0++)
        for (int i1=0; i1<nperms[n1]; i1++)
        for (int i2=0; i2<nperms[n2]; i2++) {
            int perm[6], inv[6], pos=0;
            for (int k=0;k<n0;k++) perm[pos++]=byc[oc0][perms[n0][i0][k]];
            for (int k=0;k<n1;k++) perm[pos++]=byc[oc1][perms[n1][i1][k]];
            for (int k=0;k<n2;k++) perm[pos++]=byc[oc2][perms[n2][i2][k]];
            for (int k=0;k<6;k++) inv[perm[k]]=k;
            Key cand; memset(&cand, 0, sizeof(Key));
            int p=0; cand.b[p++]=n0; cand.b[p++]=n1; cand.b[p++]=n2;
            for (int nv=0;nv<6;nv++) {
                int ov=perm[nv], d=F->deg[ov];
                if (d==0) continue;
                uint8_t tmp[6]; int minv=99, mini=0;
                for (int j=0;j<d;j++) {
                    int u = mir ? F->rots[ov][d-1-j] : F->rots[ov][j];
                    uint8_t nu = (uint8_t)inv[u]; tmp[j]=nu;
                    if (nu < minv) { minv=nu; mini=j; }
                }
                for (int j=0;j<d;j++) cand.b[p++]=tmp[(mini+j)%d];
            }
            uint64_t nchi = 0;
            for (int k=0;k<n_c4;k++)
                nchi |= (1ULL << get_t4(6, inv[c4_tups[k][0]], inv[c4_tups[k][1]], inv[c4_tups[k][2]], inv[c4_tups[k][3]]));
            for (int j=0;j<5;j++) cand.b[p++] = (uint8_t)((nchi >> (8*j)) & 0xFF);
            if (!has_best || memcmp(cand.b, best.b, 48) < 0) { best=cand; has_best=1; }
        }
    }
    return best;
}

typedef struct { Key k; int val; uint8_t used; } MapEntry;
static MapEntry m6_map[4096];

static uint64_t hash_key(const Key *k) {
    uint64_t h = 1469598103934665603ULL;
    for (int i=0;i<48;i++) { h ^= k->b[i]; h *= 1099511628211ULL; }
    return h;
}
static void map_put(const Key *k, int val) {
    size_t idx = (size_t)hash_key(k) & 4095;
    while (m6_map[idx].used) idx = (idx + 1) & 4095;
    m6_map[idx].k = *k; m6_map[idx].val = val; m6_map[idx].used = 1;
}
static int map_get(const Key *k) {
    size_t idx = (size_t)hash_key(k) & 4095;
    while (m6_map[idx].used) {
        if (memcmp(m6_map[idx].k.b, k->b, 48) == 0) return m6_map[idx].val;
        idx = (idx + 1) & 4095;
    }
    return -1;
}

static void restrict_6(const Flag *F7, int del_v, Flag *F6) {
    F6->V = 6;
    int mp[7], nv = 0;
    for (int v=0;v<7;v++) { if (v==del_v) { mp[v]=-1; continue; } mp[v]=nv; F6->cols[nv]=F7->cols[v]; nv++; }
    for (int v=0;v<7;v++) {
        if (v==del_v) continue;
        int rv=mp[v], nd=0;
        for (int j=0;j<F7->deg[v];j++) { int u=F7->rots[v][j]; if (u!=del_v) F6->rots[rv][nd++]=mp[u]; }
        F6->deg[rv]=nd;
    }
    uint64_t nc = 0;
    for (int a=0;a<7;a++) if (a!=del_v)
    for (int b=a+1;b<7;b++) if (b!=del_v)
    for (int c=b+1;c<7;c++) if (c!=del_v)
    for (int d=c+1;d<7;d++) if (d!=del_v)
        if ((F7->chi4 >> tuple4_id_7[a][b][c][d]) & 1ULL)
            nc |= (1ULL << tuple4_id_6[mp[a]][mp[b]][mp[c]][mp[d]]);
    F6->chi4 = nc;
}

/* Cyclic orientation of (a, b, c) in rot of vertex v: returns 0 if (a,b,c) is cyclic, 1 if reversed */
static inline int cyc3(const int rot_pos[7][7], int v, int a, int b, int c) {
    int pa = rot_pos[v][a], pb = rot_pos[v][b], pc = rot_pos[v][c];
    return (((pa < pb) + (pb < pc) + (pc < pa)) == 2) ? 0 : 1;
}

/* Bipartite crossing cr(u1, u2; w1, w2) where u1,u2 have SAME color cU, and w1,w2 have color != cU */
static inline int bip_cr(const Flag *F, const int rot_pos[7][7], int u1, int u2, int w1, int w2) {
    if (F->cols[w1] == F->cols[w2]) {
        return (int)((F->chi4 >> get_t4(7, u1, u2, w1, w2)) & 1ULL);
    } else {
        /* K_{2,1,1} on {u1, u2} of color cU, w1, w2 of other two colors */
        return (cyc3(rot_pos, w1, u1, u2, w2) == cyc3(rot_pos, w2, u1, u2, w1)) ? 1 : 0;
    }
}

static int part_to_id(int c0, int c1, int c2) {
    int a[3] = {c0, c1, c2};
    if (a[0]<a[1]) { int t=a[0];a[0]=a[1];a[1]=t; }
    if (a[1]<a[2]) { int t=a[1];a[1]=a[2];a[2]=t; }
    if (a[0]<a[1]) { int t=a[0];a[0]=a[1];a[1]=t; }
    const int P[8][3] = {{7,0,0},{6,1,0},{5,2,0},{5,1,1},{4,3,0},{4,2,1},{3,3,1},{3,2,2}};
    for (int i=0;i<8;i++) if (a[0]==P[i][0] && a[1]==P[i][1] && a[2]==P[i][2]) return i;
    return -1;
}

#define N_ZAR 22

typedef struct {
    int32_t part_id;
    int32_t c22_num;
    int32_t c211_num;
    int16_t sub6[7];
    int16_t pad;
    int32_t zar_num[N_ZAR]; /* exact integer sum over all 5040 ordered 7-tuples (or sym-normalized) of (4*cr - 1) * w */
} Flag7Meta;

int main(int argc, char **argv) {
    const char *m6_path = (argc > 1) ? argv[1] : "m6_flags.txt";
    const char *in_path = (argc > 2) ? argv[2] : "flags_m7.bin";
    const char *out_path = (argc > 3) ? argv[3] : "m7_tier1_data.bin";
    init_tables();
    /* Load m6_flags.txt into hash map */
    FILE *fm6 = fopen(m6_path, "r");
    if (!fm6) { fprintf(stderr, "No %s\n", m6_path); return 1; }
    int n6; fscanf(fm6, "%d", &n6);
    for (int i=0;i<n6;i++) {
        int idx, bad; fscanf(fm6, "%d %d", &idx, &bad);
        Flag F; F.V = 6;
        for (int v=0;v<6;v++) { int c; fscanf(fm6, "%d", &c); F.cols[v]=c; }
        for (int v=0;v<6;v++) {
            int d; fscanf(fm6, "%d", &d); F.deg[v]=d;
            for (int j=0;j<d;j++) { int u; fscanf(fm6, "%d", &u); F.rots[v][j]=u; }
        }
        int nc4; fscanf(fm6, "%d", &nc4); F.chi4 = 0;
        for (int j=0;j<nc4;j++) {
            int a1,a2,b1,b2,val; fscanf(fm6, "%d %d %d %d %d", &a1,&a2,&b1,&b2,&val);
            if (val) F.chi4 |= (1ULL << get_t4(6, a1, a2, b1, b2));
        }
        Key k = canonical_key_6(&F);
        map_put(&k, idx);
    }
    fclose(fm6);

    FILE *fin = fopen(in_path, "rb");
    if (!fin) { fprintf(stderr, "No %s\n", in_path); return 1; }
    fseek(fin, 0, SEEK_END);
    size_t fsz = ftell(fin);
    fseek(fin, 0, SEEK_SET);
    size_t N7 = fsz / sizeof(Flag);
    printf("Processing N7 = %zu m=7 flags...\n", N7); fflush(stdout);

    FILE *fout = fopen(out_path, "wb");
    if (!fout) { fprintf(stderr, "Cannot open %s\n", out_path); return 1; }
    uint32_t header[2] = {(uint32_t)N7, (uint32_t)N_ZAR};
    fwrite(header, sizeof(uint32_t), 2, fout);

    clock_t t0 = clock();
    Flag F;
    for (size_t fi = 0; fi < N7; fi++) {
        fread(&F, sizeof(Flag), 1, fin);
        Flag7Meta M;
        memset(&M, 0, sizeof(M));
        int cc[3] = {0,0,0};
        for (int v=0;v<7;v++) cc[F.cols[v]]++;
        M.part_id = part_to_id(cc[0], cc[1], cc[2]);

        int rot_pos[7][7];
        for (int v=0;v<7;v++) for (int j=0;j<F.deg[v];j++) rot_pos[v][F.rots[v][j]] = j;

        /* 1. Exact c22_num and c211_num */
        int c22 = 0, c211 = 0;
        for (int a=0;a<7;a++) for (int b=a+1;b<7;b++) for (int c=b+1;c<7;c++) for (int d=c+1;d<7;d++) {
            int vs[4]={a,b,c,d}, cnt[3]={0,0,0};
            for (int k=0;k<4;k++) cnt[F.cols[vs[k]]]++;
            int nz = (cnt[0]==0)+(cnt[1]==0)+(cnt[2]==0);
            if (nz==1 && (cnt[0]==2 || cnt[1]==2)) {
                if ((F.chi4 >> tuple4_id_7[a][b][c][d]) & 1ULL) c22++;
            } else if (nz==0) {
                int cA = (cnt[0]==2)?0:((cnt[1]==2)?1:2);
                int a1=-1,a2=-1,bb=-1,cv=-1;
                for (int k=0;k<4;k++) {
                    if (F.cols[vs[k]]==cA) { if (a1<0) a1=vs[k]; else a2=vs[k]; }
                    else { if (bb<0) bb=vs[k]; else cv=vs[k]; }
                }
                if (cyc3(rot_pos, bb, a1, a2, cv) == cyc3(rot_pos, cv, a1, a2, bb)) c211++;
            }
        }
        M.c22_num = c22;
        M.c211_num = c211;

        /* 2. Exact sub6_id[0..6] */
        for (int dv=0; dv<7; dv++) {
            Flag sub6; restrict_6(&F, dv, &sub6);
            Key k6 = canonical_key_6(&sub6);
            int id6 = map_get(&k6);
            if (id6 < 0) { fprintf(stderr, "ERROR: sub6 not found for flag %zu!\n", fi); return 2; }
            M.sub6[dv] = (int16_t)id6;
        }

        /* 3. Exact Zarankiewicz rows 0..21!
         * Loop over all ordered triples (s0, s1, s2) of distinct vertices (7*6*5 = 210),
         * then split the remaining 4 vertices into unordered pair {u1, u2} and {w1, w2} (6 ordered splits of {u,w})!
         * Multiply by 4*1 = 4 for unordered pair symmetry -> wait: sum over ALL 210 ordered triples
         * and ALL 6 splits (u1<u2, w1<w2) = 1260 terms (exact 1/4 of 5040)!
         * So every row is an EXACT sum of (4*cr - 1) * w_U(u1)*w_U(u2)*w_W(w1)*w_W(w2) over those 1260 terms!
         */
        /* Global rows 0 and 1: sum over all C(7,4) 4-sets, scaled by 1260 / 35 = 36? Even simpler:
         * Just compute global K_{n,n} and K_{n,2n} inside the same loop over (u1,u2; w1,w2) ignoring sigma! */
        for (int s0=0; s0<7; s0++)
        for (int s1=0; s1<7; s1++) if (s1!=s0)
        for (int s2=0; s2<7; s2++) if (s2!=s0 && s2!=s1) {
            int rem[4], nr=0;
            for (int v=0;v<7;v++) if (v!=s0 && v!=s1 && v!=s2) rem[nr++]=v;

            int cs0=F.cols[s0], cs1=F.cols[s1], cs2=F.cols[s2];
            int is_R1 = (cs0==cs1 && cs1==cs2);
            int is_R2 = (cs0==cs1 && cs1!=cs2);

            int chi[4] = {-1,-1,-1,-1};
            if (is_R1) {
                for (int r=0;r<4;r++) if (F.cols[rem[r]] != cs0) chi[r] = cyc3(rot_pos, rem[r], s0, s1, s2);
            } else if (is_R2) {
                int cC = 3 - cs0 - cs2;
                for (int r=0;r<4;r++) if (F.cols[rem[r]] == cC) chi[r] = cyc3(rot_pos, rem[r], s0, s1, s2);
            }

            /* 6 ordered splits of rem[0..3] into U={rem[a], rem[b]} (a<b) and W={rem[c], rem[d]} (c<d) */
            static const int spl[6][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2},{1,2,0,3},{1,3,0,2},{2,3,0,1}};
            for (int si=0; si<6; si++) {
                int ia=spl[si][0], ib=spl[si][1], ic=spl[si][2], id=spl[si][3];
                int u1=rem[ia], u2=rem[ib], w1=rem[ic], w2=rem[id];
                int cu1=F.cols[u1], cu2=F.cols[u2], cw1=F.cols[w1], cw2=F.cols[w2];
                if (cu1 != cu2 || cw1 == cu1 || cw2 == cu1) continue; /* U must be monochromatic and disjoint in color from W! */
                int val = 4 * bip_cr(&F, rot_pos, u1, u2, w1, w2) - 1; /* 4*cr - 1 in {-1, +3} */

                /* Row 0: Global K_{n,n} (W monochromatic) */
                if (cw1 == cw2) M.zar_num[0] += val;
                /* Row 1: Global K_{n,2n} (any W != cU) */
                M.zar_num[1] += val;

                if (is_R1) {
                    int cA = cs0;
                    int x1 = chi[ia], x2 = chi[ib], y1 = chi[ic], y2 = chi[id];
                    /* R1 cases with U subset B (cu1 != cA), W subset C (cw1==cw2 && cw1!=cA) */
                    if (cu1 != cA && cw1 == cw2 && cw1 != cA) {
                        if (x1==0 && x2==0 && y1==0 && y2==0) M.zar_num[2] += val; /* K_{B0, C0} */
                        if (x1==0 && x2==0 && y1==1 && y2==1) M.zar_num[3] += val; /* K_{B0, C1} */
                        if (x1==0 && x2==0)                   M.zar_num[4] += val; /* K_{B0, C} */
                        /* Weighted (2,1) x (2,1) and (2,1) x (1,2) */
                        int wu = (x1==0?2:1)*(x2==0?2:1);
                        int wv1 = (y1==0?2:1)*(y2==0?2:1);
                        int wv2 = (y1==0?1:2)*(y2==0?1:2);
                        M.zar_num[12] += val * wu * wv1;
                        M.zar_num[13] += val * wu * wv2;
                    }
                    /* R1 cases with U subset A' (cu1 == cA) */
                    if (cu1 == cA) {
                        /* K_{A', B0}: W monochromatic in B0 */
                        if (cw1 == cw2 && y1==0 && y2==0) M.zar_num[5] += val;
                        /* K_{A', B0 u C0}: y1==0 && y2==0 (any colors != cA) */
                        if (y1==0 && y2==0) M.zar_num[6] += val;
                        /* K_{A', B0 u C1}: pick a canonical choice for B vs C!
                         * Specifically sum over BOTH choices of (cB, cC):
                         * if w1,w2 same color -> counts once for B0 (y1=y2=0) and once for C1 (y1=y2=1);
                         * if w1,w2 diff colors -> counts when y1 != y2 (each pair {B,C} matches once)! */
                        if (cw1 == cw2) {
                            if ((y1==0 && y2==0) || (y1==1 && y2==1)) M.zar_num[7] += val;
                        } else {
                            if (y1 != y2) M.zar_num[7] += val;
                        }
                        /* Row 19: K_{A', B u C0} (sum over both choices of which non-A color is B vs C):
                         * Weight = #{(cB, cC) : w1, w2 in B u C0}! */
                        int cnt19 = 0;
                        for (int cB = 0; cB < 3; cB++) if (cB != cA) {
                            int ok1 = (cw1 == cB) || (y1 == 0);
                            int ok2 = (cw2 == cB) || (y2 == 0);
                            if (ok1 && ok2) cnt19++;
                        }
                        M.zar_num[19] += val * cnt19;
                    }
                    /* R1 cases with U subset B (cu1 != cA), W subset A' u C_? */
                    if (cu1 != cA) {
                        int cC = 3 - cA - cu1;
                        int w1_in_C0 = (cw1==cC && y1==0), w2_in_C0 = (cw2==cC && y2==0);
                        int w1_in_C1 = (cw1==cC && y1==1), w2_in_C1 = (cw2==cC && y2==1);
                        int w1_in_A  = (cw1==cA),          w2_in_A  = (cw2==cA);
                        if (x1==0 && x2==0) {
                            if ((w1_in_A||w1_in_C0) && (w2_in_A||w2_in_C0)) M.zar_num[8] += val;  /* K_{B0, A'uC0} */
                            if ((w1_in_A||w1_in_C1) && (w2_in_A||w2_in_C1)) M.zar_num[9] += val;  /* K_{B0, A'uC1} */
                            M.zar_num[10] += val;                                                  /* K_{B0, A'uC} */
                        }
                        if ((w1_in_A||w1_in_C0) && (w2_in_A||w2_in_C0)) M.zar_num[11] += val;      /* K_{B, A'uC0} */
                    }
                } else if (is_R2) {
                    int cA = cs0, cB = cs2, cC = 3 - cA - cB;
                    int x1 = chi[ia], x2 = chi[ib], y1 = chi[ic], y2 = chi[id];
                    /* U = C0 (cu1 == cC, x1==0, x2==0) */
                    if (cu1 == cC && x1==0 && x2==0) {
                        if (cw1==cA && cw2==cA) M.zar_num[14] += val; /* K_{C0, A'} */
                        if (cw1==cB && cw2==cB) M.zar_num[15] += val; /* K_{C0, B'} */
                        M.zar_num[16] += val;                          /* K_{C0, A'uB'} */
                        int w20 = (cw1==cA?2:1)*(cw2==cA?2:1);
                        int w21 = (cw1==cB?2:1)*(cw2==cB?2:1);
                        M.zar_num[20] += val * w20;
                        M.zar_num[21] += val * w21;
                    }
                    /* U = A', W = B' u C0 */
                    if (cu1 == cA) {
                        int ok1 = (cw1==cB) || (cw1==cC && y1==0);
                        int ok2 = (cw2==cB) || (cw2==cC && y2==0);
                        if (ok1 && ok2) M.zar_num[17] += val;
                    }
                    /* U = B', W = A' u C0 */
                    if (cu1 == cB) {
                        int ok1 = (cw1==cA) || (cw1==cC && y1==0);
                        int ok2 = (cw2==cA) || (cw2==cC && y2==0);
                        if (ok1 && ok2) M.zar_num[18] += val;
                    }
                }
            }
        }
        fwrite(&M, sizeof(Flag7Meta), 1, fout);
    }
    fclose(fin);
    fclose(fout);
    printf("Done! Wrote m7_tier1_data.bin (%.2fs)\n", (double)(clock()-t0)/CLOCKS_PER_SEC);
    return 0;
}
