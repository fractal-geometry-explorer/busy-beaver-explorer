/* How close the head comes to one end of the tape, window by window.

   usage: endwatch MACHINE STEPS L|R WINDOW D
   For each window of WINDOW steps: the smallest distance from the head to the chosen end of the visited tape (the
   leftmost visited cell for L, the rightmost for R).  At the end: where that end is, the step of the last new cell
   there, and the last step at which the head was within D cells of it.  Plain direct simulation. */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: endwatch MACHINE STEPS L|R WINDOW D\n"); return 1; }
    char *M = argv[1]; long long N = atoll(argv[2]); char side = argv[3][0];
    long long win = atoll(argv[4]); long d = atol(argv[5]);
    int W[6][2], Dr[6][2], Q[6][2];
    for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) {
        char *t = M + 7 * i + 3 * b;
        if (t[0] == '-') { Q[i][b] = -1; continue; }
        W[i][b] = t[0] - '0'; Dr[i][b] = t[1] == 'R' ? 1 : -1; Q[i][b] = t[2] - 'A';
    }
    long S = 1L << 26; unsigned char *tp = calloc(S, 1);
    long p = S / 2, lo = p, hi = p; int q = 0;
    long long lastnew = 0, lastnear = 0; long best = -1;
    for (long long n = 0; n < N; n++) {
        int b = tp[p];
        if (Q[q][b] < 0) { printf("HALT at step %lld\n", n); return 0; }
        tp[p] = W[q][b]; p += Dr[q][b]; q = Q[q][b];
        if (p < 1 || p >= S - 1) { printf("tape array exhausted at step %lld\n", n); return 1; }
        if (p < lo) { lo = p; if (side == 'L') lastnew = n + 1; }
        if (p > hi) { hi = p; if (side == 'R') lastnew = n + 1; }
        long dist = side == 'L' ? p - lo : hi - p;
        if (dist <= d) lastnear = n + 1;
        if (best < 0 || dist < best) best = dist;
        if ((n + 1) % win == 0) {
            printf("steps %lld..%lld: closest approach to the %s end %ld cells (tape %ld..%ld)\n",
                   n + 1 - win, n + 1, side == 'L' ? "left" : "right", best, lo - S / 2, hi - S / 2);
            fflush(stdout); best = -1;
        }
    }
    printf("%s: %s end at cell %ld; last new cell there at step %lld; last within %ld cells at step %lld (of %lld)\n",
           M, side == 'L' ? "left" : "right", side == 'L' ? lo - S / 2 : hi - S / 2, lastnew, d, lastnear, N);
    return 0;
}
