/* Splice test: do tapes that look like the run's own tape, window for window, halt?
   Takes the machine's tape at a random step (log-uniform in [LO, HI)), picks two places on one side of the head where the same
   WIN cells stand, and leaves out (or writes twice) the stretch from the one to the other.  Every WIN-cell window of
   the new tape occurs in the old one.  Then runs it for STEPS steps and counts the halts by tenfold of steps.

   gcc -O2 -o splice splice.c;  ./splice MACHINE TRIALS STEPS [WIN=12] [LO=1e4] [HI=1e6] [SEED=1] [SPLICES=1]           */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CELLS (1 << 23)
static unsigned char tape[CELLS], old[CELLS], wr[6][2];
static int mv[6][2], nx[6][2];
static unsigned long seed;

static double rnd(void) {
    seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
    return (seed >> 11) / 9007199254740992.0;
}

/* runs until the halt, the step limit or the end of the array; returns the steps made, *end = 1 halt, 2 array */
static long run(long *pp, int *qq, long steps, long *lo, long *hi, int *end) {
    long p = *pp, i;
    int q = *qq;
    *end = 0;
    for (i = 0; i < steps; i++) {
        int b = tape[p];
        if (nx[q][b] < 0) { *end = 1; break; }
        tape[p] = wr[q][b];
        int d = mv[q][b];
        q = nx[q][b];
        p += d;
        if (p < *lo) *lo = p;
        if (p > *hi) *hi = p;
        if (p < 2 || p > CELLS - 3) { *end = 2; break; }
    }
    *pp = p; *qq = q;
    return i;
}

int main(int argc, char **argv) {
    const char *m = argv[1];
    int trials = atoi(argv[2]), win = argc > 4 ? atoi(argv[4]) : 12, splices = argc > 8 ? atoi(argv[8]) : 1;
    long steps = atof(argv[3]);
    double from = argc > 5 ? atof(argv[5]) : 1e4, to = argc > 6 ? atof(argv[6]) : 1e6;
    long halts[12] = {0}, done = 0, none = 0, array = 0;
    seed = 88172645463325252UL ^ ((argc > 7 ? atol(argv[7]) : 1) * 2654435761UL);
    for (int q = 0; q < 6; q++)
        for (int b = 0; b < 2; b++) {
            const char *t = m + 7 * q + 3 * b;
            wr[q][b] = t[0] == '1'; mv[q][b] = t[1] == 'R' ? 1 : -1;
            nx[q][b] = t[2] >= 'A' && t[2] <= 'F' ? t[2] - 'A' : -1;
        }
    for (int k = 0; k < trials; k++) {
        long p = CELLS / 2, lo = p, hi = p, n = 0;
        int q = 0, end;
        memset(tape, 0, CELLS);
        run(&p, &q, (long)exp(log(from) + rnd() * (log(to) - log(from))), &lo, &hi, &end);
        for (int s = 0; s < splices; s++)
            for (int t = 0; t < 200; t++) {
                long i = lo + rnd() * (hi - lo - win), j = lo + rnd() * (hi - lo - win);
                /* look for the next place to the right of j with the window of i */
                if (i < lo) break;
                while (j <= hi - win && (j == i || memcmp(tape + i, tape + j, win))) j++;
                if (j > hi - win) continue;
                if (i > j) { long x = i; i = j; j = x; }
                if (!(j + win <= p || i > p)) continue;
                memcpy(old + lo, tape + lo, hi + 1 - lo);
                if (rnd() < .5) {                                        /* leave out [i, j) */
                    if (j + win <= p) { memcpy(tape + lo + j - i, old + lo, i - lo); memset(tape + lo, 0, j - i); }
                    else { memcpy(tape + i, old + j, hi + 1 - j); memset(tape + hi + 1 - (j - i), 0, j - i); }
                } else if (j + win <= p) {                               /* write [i, j) twice */
                    memcpy(tape + lo - (j - i), old + lo, j - lo); lo -= j - i;
                } else {
                    memcpy(tape + j, old + i, hi + 1 - i); hi += j - i;
                }
                n++;
                break;
            }
        if (n < splices) { none++; continue; }
        done++;
        long made = run(&p, &q, steps, &lo, &hi, &end);
        if (end == 1) halts[made < 10 ? 0 : (int)log10(made + .5)]++;
        if (end == 2) array++;
    }
    long sum = 0;
    for (int d = 0; d < 12; d++) sum += halts[d];
    printf("%s spliced %ld halts %ld by decade", m, done, sum);
    for (int d = 0; d < 9; d++) printf(" %ld", halts[d]);
    printf(" (no place %ld, array %ld)\n", none, array);
    return 0;
}
