/* The tape at each C-phase visit of the head to the left end.

   usage: cvisits MACHINE STEPS > visits.txt
   Prints a line "step offset tape" each time the head arrives at the leftmost visited cell (or the one next to it)
   in state C after an excursion of more than 30 cells; tape is the visited tape from the left end, as 0s and 1s.
   Written for 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---; read it with py/cvisit_blocks.py. */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: cvisits MACHINE STEPS\n"); return 1; }
    char *M = argv[1]; long long N = atoll(argv[2]);
    int W[6][2], D[6][2], Q[6][2];
    for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) {
        char *t = M + 7 * i + 3 * b;
        if (t[0] == '-') { Q[i][b] = -1; continue; }
        W[i][b] = t[0] - '0'; D[i][b] = t[1] == 'R' ? 1 : -1; Q[i][b] = t[2] - 'A';
    }
    long S = 1L << 26; unsigned char *tp = calloc(S, 1);
    long p = S / 2, lo = p, hi = p, far = p; int q = 0;
    for (long long n = 0; n < N; n++) {
        int b = tp[p];
        if (Q[q][b] < 0) { printf("HALT %lld\n", n); return 0; }
        tp[p] = W[q][b]; long op = p; p += D[q][b]; q = Q[q][b];
        if (p < 1 || p >= S - 1) { fprintf(stderr, "tape array exhausted at step %lld\n", n); return 1; }
        if (p < lo) lo = p;
        if (p > hi) hi = p;
        if (p > far) far = p;
        if (p <= lo + 1 && op > p) {
            if (far - lo > 30 && q == 2) {
                printf("%lld %ld ", n + 1, p - lo);
                for (long i = lo; i <= hi; i++) putchar('0' + tp[i]);
                putchar('\n');
            }
            far = p;
        }
    }
    return 0;
}
