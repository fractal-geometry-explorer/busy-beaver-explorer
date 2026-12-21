#include "base.h"
/* Test 2: along the real orbit from y(3,0,5), zigzag starts with a=1 mod 3, j even: counts by type, a mod 2, j mod 4, d mod 4 */
int main(int argc, char **argv) {
    long long N = atoll(argv[1]);
    int t = y; I v[3] = {3, 0, 5};
    static long long C[2][2][2][4];  /* type, a&1, (j/2)&1, d&3 */
    for (long long p = 0; p < N; p++) {
        I a = v[0], j = v[1], r = v[2];
        if (a % 3 == 1 && (j & 1) == 0) {
            int b = t == Y; I d = r - a / 3 - (b ? 3 : 2);
            C[b][a & 1][(j / 2) & 1][d & 3]++;
        }
        W fr, st; if (!onepass(&t, v, &fr, &st)) { printf("HALT at %lld\n", p); return 0; }
        if (v[0] > (1LL << 60) || v[2] > (1LL << 60)) { printf("overflow at %lld\n", p); break; }
    }
    for (int b = 0; b < 2; b++) for (int ap = 0; ap < 2; ap++) for (int jp = 0; jp < 2; jp++)
        printf("%c a%%2=%d (j/2)%%2=%d  d%%4: %lld %lld %lld %lld\n", b ? 'Y' : 'y', ap, jp, C[b][ap][jp][0], C[b][ap][jp][1], C[b][ap][jp][2], C[b][ap][jp][3]);
    printf("final a=%lld j=%lld r=%lld\n", v[0], v[1], v[2]);
}
