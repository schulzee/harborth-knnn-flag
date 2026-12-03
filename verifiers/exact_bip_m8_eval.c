/*
 * UB-free, bounds-checked, overflow-checked exact 128-bit integer evaluator
 * (-O3 -shared -fPIC) for m=8 2-color bipartite PSD blocks
 * (m8_bip_s6l7.bin and m8_bip_s2s4.bin).
 *
 * Given an exact symmetric integer PSD matrix Z_int (kf x kf, int64_t[kf*kf],
 * constructed in Python as sum_k W_k * V_k * V_k^T with W_k in Z_{>0}, V_k in Z^{kf}):
 * accumulates
 *   acc[fi] += scale_mul * sum_{e in blk t} (int128)e.val * (int128)Z_int[e.r * kf + e.c]
 * into signed 128-bit split arrays (out_hi[N8], out_lo[N8]) representing
 *   (int128)out_hi[fi] * 2^64 + (uint128)out_lo[fi],
 * using strictly unsigned bit-shifts (zero C11/C17 UB) and __builtin_*_overflow
 * checks on every multiply and add (zero silent overflow).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { int32_t fi; int16_t r, c; int32_t val; } Entry;
typedef struct { uint32_t kf, nnz, norm; Entry *ents; } Block;

static uint32_t g_N8 = 0, g_nt = 0;
static Block *g_blks = NULL;

void reset_blocks_exact(void) {
    if (g_blks) {
        for (uint32_t t = 0; t < g_nt; t++) {
            free(g_blks[t].ents);
        }
        free(g_blks);
        g_blks = NULL;
    }
    g_N8 = 0;
    g_nt = 0;
}

int load_blocks_exact(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); return -1; }
    uint32_t n8 = 0, nt = 0;
    if (fread(&n8, 4, 1, f) != 1 || fread(&nt, 4, 1, f) != 1) { fclose(f); return -2; }
    if (g_N8 == 0) g_N8 = n8;
    else if (g_N8 != n8) { fclose(f); return -5; }
    Block *nb = (Block *)realloc(g_blks, (size_t)(g_nt + nt) * sizeof(Block));
    if (!nb) { fclose(f); return -6; }
    g_blks = nb;
    for (uint32_t i = 0; i < nt; i++) {
        uint32_t t = g_nt + i;
        g_blks[t].ents = NULL;
        if (fread(&g_blks[t].kf, 4, 1, f) != 1 ||
            fread(&g_blks[t].nnz, 4, 1, f) != 1 ||
            fread(&g_blks[t].norm, 4, 1, f) != 1) { fclose(f); return -3; }
        g_blks[t].ents = (Entry *)malloc((size_t)g_blks[t].nnz * sizeof(Entry));
        if (g_blks[t].nnz > 0 && !g_blks[t].ents) { fclose(f); return -7; }
        if (g_blks[t].nnz > 0 && fread(g_blks[t].ents, sizeof(Entry), g_blks[t].nnz, f) != g_blks[t].nnz) {
            fclose(f); return -4;
        }
    }
    g_nt += nt;
    fclose(f);
    return 0;
}

void get_meta_exact(uint32_t *N8_out, uint32_t *nt_out, uint32_t *kf_out, uint32_t *nnz_out, uint32_t *norm_out) {
    *N8_out = g_N8;
    *nt_out = g_nt;
    for (uint32_t t = 0; t < g_nt; t++) {
        kf_out[t] = g_blks[t].kf;
        nnz_out[t] = g_blks[t].nnz;
        norm_out[t] = g_blks[t].norm;
    }
}

int eval_block_i128(int t, int64_t scale_mul, const int64_t *Z_int,
                    int64_t *out_hi, uint64_t *out_lo) {
    if (t < 0 || (uint32_t)t >= g_nt || scale_mul <= 0) return -1;
    const Block *B = &g_blks[t];
    uint32_t kf = B->kf;
    const Entry *e = B->ents;
    uint32_t nnz = B->nnz;
    __int128 sm = (__int128)scale_mul;

    __int128 *tmp = (__int128 *)calloc(g_N8, sizeof(__int128));
    if (!tmp) return -2;

    for (uint32_t i = 0; i < nnz; i++) {
        int32_t fi = e[i].fi;
        int16_t r = e[i].r;
        int16_t c = e[i].c;
        if (fi < 0 || (uint32_t)fi >= g_N8 || r < 0 || (uint32_t)r >= kf || c < 0 || (uint32_t)c >= kf) {
            free(tmp);
            return -10;
        }
        int64_t zv = Z_int[(size_t)r * (size_t)kf + (size_t)c];
        __int128 prod = 0;
        if (__builtin_mul_overflow((__int128)e[i].val, (__int128)zv, &prod)) {
            free(tmp);
            return -11;
        }
        __int128 next_tmp = 0;
        if (__builtin_add_overflow(tmp[fi], prod, &next_tmp)) {
            free(tmp);
            return -12;
        }
        tmp[fi] = next_tmp;
    }

    for (uint32_t fi = 0; fi < g_N8; fi++) {
        if (tmp[fi] == 0) continue;
        __int128 scaled = 0;
        if (__builtin_mul_overflow(tmp[fi], sm, &scaled)) {
            free(tmp);
            return -13;
        }
        unsigned __int128 ucur = (((unsigned __int128)(uint64_t)out_hi[fi]) << 64)
                               | (unsigned __int128)out_lo[fi];
        __int128 cur = (__int128)ucur;
        __int128 nxt = 0;
        if (__builtin_add_overflow(cur, scaled, &nxt)) {
            free(tmp);
            return -14;
        }
        unsigned __int128 unxt = (unsigned __int128)nxt;
        out_hi[fi] = (int64_t)(uint64_t)(unxt >> 64);
        out_lo[fi] = (uint64_t)unxt;
    }

    free(tmp);
    return 0;
}
