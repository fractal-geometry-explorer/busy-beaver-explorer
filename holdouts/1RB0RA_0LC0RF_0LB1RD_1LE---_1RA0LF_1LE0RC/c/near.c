/* How close the run of 1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC comes to halting.

   The machine halts exactly 4 steps after state A reads a 0 that has four 1s directly on its right
   (A0 1RB, B1 0RF, F1 0LE, E... see the README, section "The halting pattern").  This program runs the machine
   from blank tape and, each time A reads a 0, counts the 1s directly right of the head (k, capped at 6).
   It prints the steps of all events with k >= 3 and the histogram of k.

   usage: gcc -O2 -o near near.c && ./near 2e10          (about 3 minutes)
          ./near 2e10 quiet                              (histogram only)
*/
#include <stdio.h>
#include <stdlib.h>
#define N (1 << 24)
static unsigned char tape[N];
int main(int argc, char **argv) {
    const char *M = "1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC";
    long long maxs = argc > 1 ? (long long)atof(argv[1]) : 1000000000LL, s;
    int quiet = argc > 2, T[6][2][3], st = 0;
    long h = N / 2;
    long long cnt[8] = {0}, first[8] = {0}, last[8] = {0};
    for (int i = 0; i < 6; i++)
        for (int r = 0; r < 2; r++) {
            const char *x = M + 7 * i + 3 * r;
            if (x[2] == '-') T[i][r][2] = -1;
            else { T[i][r][0] = x[0] - '0'; T[i][r][1] = x[1] == 'R' ? 1 : -1; T[i][r][2] = x[2] - 'A'; }
        }
    for (s = 0; s < maxs; s++) {
        int r = tape[h], *a;
        if (st == 0 && r == 0) {
            int k = 0;
            while (k < 6 && tape[h + 1 + k]) k++;
            if (!cnt[k]) first[k] = s;
            cnt[k]++;
            last[k] = s;
            if (k >= 3 && !quiet) printf("k=%d at step %lld\n", k, s);
        }
        a = T[st][r];
        if (a[2] < 0) { printf("HALT at step %lld\n", s); break; }
        if (h < 2 || h > N - 8) { printf("tape too small\n"); return 1; }
        tape[h] = a[0]; h += a[1]; st = a[2];
    }
    printf("%lld steps; A read a 0 with k ones directly on its right:\n", s);
    for (int k = 0; k < 7; k++)
        printf("  k=%d: %lld times, first at step %lld, last at step %lld\n", k, cnt[k], first[k], last[k]);
    return 0;
}
