/* psqodds.c: psq.c (next of Phases.lean) instrumented: at each pass start record the
   ratio c/W (W = 2a + c) in log2 bins, split by parity of c, and log pass starts with c < W/2^10. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef unsigned long long ull;
int main(int argc, char **argv) {
    ull N = strtoull(argv[1], 0, 10);
    int ps = 1; ll a = 0, m = 0, c = 2; ull i = 0, npass = 0;
    /* hist[p][k][e]: pass starts with parity p, c*2^k < W (k=0..40), in width epoch e = floor(log2 W) */
    static ull hist[2][41][64]; static ull cnt[64];
    FILE *lg = fopen(argv[2], "w");
    ll prevpar = 0; ull flips[64] = {0};
    for (; i < N; i++) {
        if (ps) {
            npass++;
            if (c <= 1) { printf("HALT phase %llu PS %lld %lld\n", i, a, c); return 1; }
            ll W = 2*a + c; int e = 63 - __builtin_clzll((ull)W); cnt[e]++;
            int p = c & 1;
            if (p != prevpar) { flips[e]++; prevpar = p; }
            for (int k = 0; k <= 40; k++) { if ((((ull)c) << k) < (ull)W) hist[p][k][e]++; else break; }
            if (p) fprintf(lg, "%llu %llu %lld %lld\n", i, npass, a, c);
            if (a == 0 && c == 2) { c = 5; continue; }
            if (a == 0) { a = 2; c = c - 2; continue; }
            ps = 0; m = 2; a = a - 1; continue;
        }
        ll R = a;
        if (R >= 1 && m >= 2 && c >= 3) { ll j = R < (c - 1) / 2 ? R : (c - 1) / 2; a = R - j; m = m + 2 * j; c = c - 2 * j; continue; }
        if (R == 0 && m >= 2 && c >= 5) { ps = 1; a = m + 2; c = c - 4; continue; }
        if (R == 0 && m >= 2 && c >= 1 && c <= 4) { ll mm = m - 2; ll t[5] = {0, 2 * mm + 8, 2 * mm + 6, 2 * mm + 11, 2 * mm + 9}; ps = 1; a = 0; c = t[c]; continue; }
        if (R == 1 && m >= 2 && (c == 1 || c == 2)) { ll mm = m - 2; ps = 1; a = 2; c = c == 1 ? 2 * mm + 6 : 2 * mm + 4; continue; }
        if (R >= 2 && m >= 2 && (c == 1 || c == 2)) { ll mm = m - 2; a = R - 2; m = 2; c = c == 1 ? 2 * mm + 8 : 2 * mm + 6; continue; }
        printf("NONE\n"); return 2;
    }
    fclose(lg);
    printf("phases %llu passes %llu\n", i, npass);
    for (int e = 0; e < 64; e++) if (cnt[e]) {
        printf("e=%d n=%llu flips=%llu", e, cnt[e], flips[e]);
        for (int p = 0; p < 2; p++) { printf(" | p%d:", p); for (int k = 0; k <= 24; k += 2) printf(" %llu", hist[p][k][e]); }
        printf("\n");
    }
    return 0;
}
