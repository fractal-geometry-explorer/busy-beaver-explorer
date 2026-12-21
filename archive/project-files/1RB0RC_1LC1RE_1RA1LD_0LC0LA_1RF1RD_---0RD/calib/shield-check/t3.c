#include "base.h"
/* d mod M along the orbit (a=1 mod 3, j even), all classes pooled and per type; ratio to uniform */
int main(int argc, char **argv) {
    long long N = atoll(argv[1]); int M = atoi(argv[2]);
    int t = y; I v[3] = {3, 0, 5};
    long long *C = calloc(2 * M, sizeof(long long)), tot[2] = {0, 0};
    for (long long p = 0; p < N; p++) {
        I a = v[0], j = v[1], r = v[2];
        if (a % 3 == 1 && (j & 1) == 0) { int b = t == Y; I d = r - a / 3 - (b ? 3 : 2); C[b * M + (((d % M) + M) % M)]++; tot[b]++; }
        W fr, st; if (!onepass(&t, v, &fr, &st)) { printf("HALT at %lld\n", p); return 0; }
    }
    double T = tot[0] + tot[1];
    printf("M=%d  pooled ratio of d=0 class to uniform: %.4f  (y %.4f, Y %.4f)\n", M,
        (C[0] + C[M]) / (T / M), C[0] / (tot[0] / (double)M), C[M] / (tot[1] / (double)M));
    double mn = 9, mx = 0; for (int k = 0; k < M; k++) { double x = (C[k] + C[M + k]) / (T / M); if (x < mn) mn = x; if (x > mx) mx = x; }
    printf("  pooled class ratios range %.4f .. %.4f\n", mn, mx);
}
