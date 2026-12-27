/* Runs 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA--- cell by cell from the tape of (L, Z) (`conf` in lean/Rebuild.lean):
 *   ... 1 1 (0 1)^L 0  C>  1  b0 0000 b1 0000 b2 0000 ...      with b0 b1 b2 ... the bits of Z, lowest first
 * usage: run_from L Z MAXSTEPS       prints HALT and the step, or the state after MAXSTEPS */
#include <stdio.h>
#include <stdlib.h>
#define SIZE (1 << 22)
static unsigned char t[SIZE];
int main(int c, char **v) {
    if (c < 4) { fprintf(stderr, "usage: run_from L Z MAXSTEPS\n"); return 1; }
    const char *m = "1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---";
    int L = atoi(v[1]); unsigned long long Z = strtoull(v[2], 0, 10), max = strtoull(v[3], 0, 10), n;
    int w[12], d[12], s[12], q = 2; unsigned char *h = t + SIZE / 2;
    for (int i = 0; i < 12; i++) { const char *p = m + 7 * (i / 2) + 3 * (i % 2); w[i] = p[0] - '0'; d[i] = p[1] == 'R' ? 1 : -1; s[i] = p[0] == '-' ? -1 : p[2] - 'A'; }
    for (int i = 0; i < L; i++) h[-2 - 2 * i] = 1;
    h[-2 - 2 * L] = h[-3 - 2 * L] = 1; h[0] = 1;
    for (int i = 0; Z >> i; i++) h[1 + 5 * i] = Z >> i & 1;
    for (n = 0; n < max; n++) {
        int k = 2 * q + *h;
        if (s[k] < 0) { printf("HALT %llu\n", n + 1); return 0; }
        *h = w[k]; h += d[k]; q = s[k];
        if (h < t + 8 || h > t + SIZE - 8) { printf("OUT %llu\n", n); return 0; }
    }
    printf("running after %llu steps\n", n); return 0;
}
