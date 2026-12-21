/* scan.c: scan C over a range for blocks (k, s, C) that realize a permutation on a fixed-width encoding
 * X_i = b_i + 3^{a_i} H (collatz_logspace.pdf, Appendix B). See ladder.py for the exact definitions; every hit
 * printed here is re-checked with exact integers by search.py.
 *
 *   scan n k s lo hi [-b b0,b1,...] [-a a0,a1,...] [-B ...] [-A ...] [-x]
 *
 * -B / -A give a different *target* encoding (offsets / exponents after the block; default: the source), for
 * blocks between two slot forms: slot i goes to j when T^k(b_i + 3^{a_i} r) = B_j + 3^{A_j} beta with
 * u = s + A_j - a_i, i.e. G = 2^k B_j - 3^u b_i - 3^{A_j} C.
 *
 * k <= 63. Default encoding: b_i = 1, a_i = i. -x: examine every slot (not only until the first failure) and
 * print near misses that reach at least n-2 distinct valid slots.
 *
 * Per slot i: r = 3^{-s} C mod 2^k, x = b_i + 3^{a_i} r, run k steps on x mod 2^64 (the low bits fix the path),
 * u = odd count, j = slot with a_j = a_i + u - s, G = carry mod p (p = 2^61 - 1). The slot is valid iff
 * G == 2^k b_j - 3^u b_i - 3^{a_j} C (mod p). This identity holds mod 2^k automatically, so a mod-p match is a
 * match of integers below 2^k p, which covers every case with k <= 63 and |b|, |C| < 2^40.
 *
 * Output: one line "HIT C g0 g1 ..." per block realizing a permutation (or "NEAR C g0 ..." with -1 for invalid
 * slots), then "HIST h0 h1 ... hn": the number of C whose first i slots are valid (i = 0..n) and "COUNT total".
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
static const uint64_t P = (1ULL << 61) - 1;

static uint64_t mulp(uint64_t a, uint64_t b) {
    u128 z = (u128)a * b;
    uint64_t lo = (uint64_t)(z & P), hi = (uint64_t)(z >> 61);
    uint64_t r = lo + hi;
    if (r >= P) r -= P;
    return r;
}
static uint64_t addp(uint64_t a, uint64_t b) { uint64_t r = a + b; if (r >= P) r -= P; return r; }
static uint64_t subp(uint64_t a, uint64_t b) { return a >= b ? a - b : a + P - b; }
static uint64_t modp_i64(int64_t v) { int64_t m = v % (int64_t)P; if (m < 0) m += P; return (uint64_t)m; }

#define TB 16
static uint8_t tu[1 << TB];      /* odd count over TB steps for low TB bits */
static uint64_t tg[1 << TB];     /* carry over TB steps (exact, < 3^16) */
static uint64_t pow3_64[128];    /* 3^e mod 2^64 */
static uint64_t pow3_p[256];     /* 3^e mod p */

static void tables(void) {
    for (uint32_t v = 0; v < (1u << TB); v++) {
        uint64_t y = v, g = 0; int u = 0;
        for (int t = 0; t < TB; t++) {
            if (y & 1) { g = 3 * g + (1ULL << t); u++; y = 3 * y + 1; }
            y >>= 1;
        }
        tu[v] = (uint8_t)u; tg[v] = g;
    }
    pow3_64[0] = 1; for (int e = 1; e < 128; e++) pow3_64[e] = pow3_64[e - 1] * 3;
    pow3_p[0] = 1; for (int e = 1; e < 256; e++) pow3_p[e] = mulp(pow3_p[e - 1], 3);
}

static int parse_list(const char *s, int64_t *out, int max) {
    int n = 0; char *end; const char *p = s;
    while (*p && n < max) { out[n++] = strtoll(p, &end, 10); p = end; if (*p == ',') p++; }
    return n;
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: scan n k s lo hi [-b ...] [-a ...] [-x]\n"); return 2; }
    int n = atoi(argv[1]), k = atoi(argv[2]), s = atoi(argv[3]);
    int64_t lo = strtoll(argv[4], 0, 10), hi = strtoll(argv[5], 0, 10);
    int64_t b[64], a[64], B[64], A[64]; int every = 0, hasB = 0, hasA = 0;
    for (int i = 0; i < n; i++) { b[i] = 1; a[i] = i; }
    for (int i = 6; i < argc; i++) {
        if (!strcmp(argv[i], "-b") && i + 1 < argc) { if (parse_list(argv[++i], b, 64) != n) { fprintf(stderr, "bad -b\n"); return 2; } }
        else if (!strcmp(argv[i], "-a") && i + 1 < argc) { if (parse_list(argv[++i], a, 64) != n) { fprintf(stderr, "bad -a\n"); return 2; } }
        else if (!strcmp(argv[i], "-B") && i + 1 < argc) { if (parse_list(argv[++i], B, 64) != n) { fprintf(stderr, "bad -B\n"); return 2; } hasB = 1; }
        else if (!strcmp(argv[i], "-A") && i + 1 < argc) { if (parse_list(argv[++i], A, 64) != n) { fprintf(stderr, "bad -A\n"); return 2; } hasA = 1; }
        else if (!strcmp(argv[i], "-x")) every = 1;
        else { fprintf(stderr, "bad arg %s\n", argv[i]); return 2; }
    }
    if (k < 1 || k > 63 || n < 1 || n > 64) { fprintf(stderr, "need 1<=k<=63, 1<=n<=64\n"); return 2; }
    tables();
    if (!hasB) for (int i = 0; i < n; i++) B[i] = b[i];
    if (!hasA) for (int i = 0; i < n; i++) A[i] = a[i];
    for (int i = 0; i < n; i++)
        if (a[i] < 0 || a[i] > 120 || A[i] < 0 || A[i] > 120) { fprintf(stderr, "exponents must be in [0,120]\n"); return 2; }
    int slot_of[256]; for (int e = 0; e < 256; e++) slot_of[e] = -1;
    for (int i = 0; i < n; i++) { if (slot_of[A[i]] >= 0) { fprintf(stderr, "repeated exponent\n"); return 2; } slot_of[A[i]] = i; }

    uint64_t mask = (k == 64) ? ~0ULL : ((1ULL << k) - 1);
    uint64_t inv3 = 0xAAAAAAAAAAAAAAABULL; /* 3^{-1} mod 2^64 */
    uint64_t inv3s = 1; for (int e = 0; e < s; e++) inv3s *= inv3;
    uint64_t two_k_p = 1; for (int e = 0; e < k; e++) two_k_p = addp(two_k_p, two_k_p);
    uint64_t bp[64], b64[64], Bp[64];
    for (int i = 0; i < n; i++) { bp[i] = modp_i64(b[i]); b64[i] = (uint64_t)b[i]; Bp[i] = modp_i64(B[i]); }
    uint64_t hist[66] = {0}; uint64_t count = 0;
    int full = k / TB, rem = k % TB;
    int g[64];

    for (int64_t C = lo; C <= hi; C++) {
        count++;
        uint64_t r = ((uint64_t)C * inv3s) & mask;
        uint64_t Cp = modp_i64(C);
        int ok = 0, used = 0;
        uint64_t usedmask = 0; int prefix = -1;
        for (int i = 0; i < n; i++) {
            /* 2^t T^t(x) = 3^u x + G: a TB-step chunk at time t multiplies G by 3^du and adds 2^t times its carry */
            uint64_t x = b64[i] + pow3_64[a[i]] * r;
            uint64_t G = 0, two_t = 1; int u = 0, t = 0;
            for (int f = 0; f < full; f++) {
                uint32_t v = (uint32_t)(x & ((1u << TB) - 1));
                int du = tu[v];
                x = (pow3_64[du] * x + tg[v]) >> TB;
                G = addp(mulp(G, pow3_p[du]), mulp(tg[v], two_t));
                for (int e = 0; e < TB; e++) two_t = addp(two_t, two_t);
                u += du; t += TB;
            }
            for (int e = 0; e < rem; e++) {
                if (x & 1) { G = addp(mulp(G, 3), two_t); u++; x = 3 * x + 1; }
                x >>= 1; two_t = addp(two_t, two_t);
            }
            int64_t aj = a[i] + u - s;
            int j = (aj >= 0 && aj < 256) ? slot_of[aj] : -1;
            int valid = 0;
            if (j >= 0) {
                uint64_t rhs = subp(subp(mulp(two_k_p, Bp[j]), mulp(pow3_p[u], bp[i])), mulp(pow3_p[aj], Cp));
                valid = (rhs == G) && !((usedmask >> j) & 1);
            }
            if (valid) { usedmask |= 1ULL << j; used++; g[i] = j; }
            else {
                g[i] = -1;
                if (prefix < 0) prefix = i;
                if (!every) break;
            }
        }
        if (prefix < 0) { prefix = n; ok = 1; }
        hist[prefix]++;
        if (ok) {
            printf("HIT %lld", (long long)C);
            for (int i = 0; i < n; i++) printf(" %d", g[i]);
            printf("\n");
        } else if (every && used >= n - 2) {
            printf("NEAR %lld", (long long)C);
            for (int i = 0; i < n; i++) printf(" %d", g[i]);
            printf("\n");
        }
    }
    printf("HIST");
    for (int i = 0; i <= n; i++) printf(" %llu", (unsigned long long)hist[i]);
    printf("\nCOUNT %llu\n", (unsigned long long)count);
    return 0;
}
