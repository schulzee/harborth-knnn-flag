/* UB-free exact __int128 streaming evaluator for m=7 Flag Algebra Certificates.
 * Uses unsigned __uint128_t bit extraction/reconstruction to avoid signed shift UB.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { uint8_t b[32]; } SFKey;
typedef struct { int32_t fi; int16_t r; int16_t c; int32_t val; } Entry;

static inline __int128 unpack_i128(int64_t hi, uint64_t lo) {
    __uint128_t u = (((__uint128_t)(uint64_t)hi) << 64) | (__uint128_t)lo;
    return (__int128)u;
}
static inline void pack_i128(__int128 v, int64_t *hi, uint64_t *lo) {
    __uint128_t u = (__uint128_t)v;
    *hi = (int64_t)(uint64_t)(u >> 64);
    *lo = (uint64_t)u;
}

static int locate_t2(FILE *f, int target_b, uint32_t *out_N7, uint32_t *out_k, uint32_t *out_nnz, uint32_t *out_norm) {
    uint32_t hdr[2];
    if (fread(hdr, 4, 2, f) != 2) return -1;
    *out_N7 = hdr[0];
    for (int b = 0; b <= target_b; b++) {
        uint32_t bh[3];
        if (fread(bh, 4, 3, f) != 3) return -1;
        *out_k = bh[0]; *out_nnz = bh[1]; *out_norm = bh[2];
        if (b < target_b) fseek(f, (long)(bh[0] * sizeof(SFKey) + (size_t)bh[1] * sizeof(Entry)), SEEK_CUR);
    }
    return 0;
}

static int locate_t3(FILE *f, int target_t, uint32_t *out_N7, uint32_t *out_nf, uint32_t *out_nnz, uint32_t *out_norm) {
    uint32_t hdr[2];
    if (fread(hdr, 4, 2, f) != 2) return -1;
    *out_N7 = hdr[0];
    uint32_t nt = hdr[1];
    if (target_t < 0 || (uint32_t)target_t >= nt) return -2;
    for (uint32_t t = 0; t < nt; t++) {
        uint32_t bh[3];
        if (fread(bh, 4, 3, f) != 3) return -3;
        long hskip = 32L + (long)bh[0] * 48L;
        if ((int)t == target_t) {
            fseek(f, hskip, SEEK_CUR);
            *out_nf = bh[0]; *out_nnz = bh[1]; *out_norm = bh[2];
            return 0;
        }
        fseek(f, hskip + (long)bh[1] * (long)sizeof(Entry), SEEK_CUR);
    }
    return -4;
}

int accum_t2_from_R_i128(const char *path, int block_id, int nr, int k_in, const int64_t *R_int,
                         int64_t mult, int64_t *acc_hi, uint64_t *acc_lo) {
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    uint32_t N7, k, nnz, norm;
    if (locate_t2(f, block_id, &N7, &k, &nnz, &norm) != 0) { fclose(f); return -2; }
    if ((int)k != k_in || (60480 % (int)norm) != 0 || (60480 / (int)norm) != (int)mult) { fclose(f); return -3; }
    fseek(f, (long)(k * sizeof(SFKey)), SEEK_CUR);

    __int128 *Z = (__int128 *)calloc((size_t)k * k, sizeof(__int128));
    for (int i = 0; i < (int)k; i++) {
        for (int j = i; j < (int)k; j++) {
            __int128 s = 0;
            for (int r = 0; r < nr; r++) s += (__int128)R_int[(size_t)r * k + i] * (__int128)R_int[(size_t)r * k + j];
            Z[(size_t)i * k + j] = s;
            Z[(size_t)j * k + i] = s;
        }
    }

    __int128 *acc = (__int128 *)malloc(N7 * sizeof(__int128));
    for (uint32_t i = 0; i < N7; i++) acc[i] = unpack_i128(acc_hi[i], acc_lo[i]);

    const size_t CHUNK = 65536;
    Entry *buf = (Entry *)malloc(CHUNK * sizeof(Entry));
    size_t rem = nnz;
    while (rem > 0) {
        size_t take = rem < CHUNK ? rem : CHUNK;
        if (fread(buf, sizeof(Entry), take, f) != take) { free(buf); free(acc); free(Z); fclose(f); return -5; }
        for (size_t i = 0; i < take; i++) {
            acc[buf[i].fi] += (__int128)mult * (__int128)buf[i].val * Z[(size_t)buf[i].r * k + buf[i].c];
        }
        rem -= take;
    }

    for (uint32_t i = 0; i < N7; i++) pack_i128(acc[i], &acc_hi[i], &acc_lo[i]);
    free(buf); free(acc); free(Z); fclose(f);
    return 0;
}

int accum_t3_from_rank1_i128(const char *path, int type_id, int nc, int k_in,
                             const int64_t *W_int, const int64_t *V_int,
                             int64_t mult, int64_t *acc_hi, uint64_t *acc_lo) {
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    uint32_t N7, nf, nnz, norm;
    if (locate_t3(f, type_id, &N7, &nf, &nnz, &norm) != 0) { fclose(f); return -2; }
    if ((int)nf != k_in || (60480 % (int)norm) != 0 || (60480 / (int)norm) != (int)mult) { fclose(f); return -3; }

    __int128 *Z = (__int128 *)calloc((size_t)nf * nf, sizeof(__int128));
    for (int c = 0; c < nc; c++) {
        if (W_int[c] < 0) { free(Z); fclose(f); return -9; }
        if (W_int[c] == 0) continue;
        const int64_t *v = V_int + (size_t)c * nf;
        __int128 w = (__int128)W_int[c];
        for (int i = 0; i < (int)nf; i++) {
            if (v[i] == 0) continue;
            __int128 wi = w * (__int128)v[i];
            for (int j = i; j < (int)nf; j++) {
                __int128 prod = wi * (__int128)v[j];
                Z[(size_t)i * nf + j] += prod;
                if (i != j) Z[(size_t)j * nf + i] += prod;
            }
        }
    }

    __int128 *acc = (__int128 *)malloc(N7 * sizeof(__int128));
    for (uint32_t i = 0; i < N7; i++) acc[i] = unpack_i128(acc_hi[i], acc_lo[i]);

    const size_t CHUNK = 65536;
    Entry *buf = (Entry *)malloc(CHUNK * sizeof(Entry));
    size_t rem = nnz;
    while (rem > 0) {
        size_t take = rem < CHUNK ? rem : CHUNK;
        if (fread(buf, sizeof(Entry), take, f) != take) { free(buf); free(acc); free(Z); fclose(f); return -5; }
        for (size_t i = 0; i < take; i++) {
            acc[buf[i].fi] += (__int128)mult * (__int128)buf[i].val * Z[(size_t)buf[i].r * nf + buf[i].c];
        }
        rem -= take;
    }

    for (uint32_t i = 0; i < N7; i++) pack_i128(acc[i], &acc_hi[i], &acc_lo[i]);
    free(buf); free(acc); free(Z); fclose(f);
    return 0;
}
