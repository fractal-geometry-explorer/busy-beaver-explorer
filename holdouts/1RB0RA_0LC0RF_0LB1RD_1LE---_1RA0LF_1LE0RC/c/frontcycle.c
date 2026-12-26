/* The front of the last stage repeats: a translated-cycler check (mirror machine 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE,
   the frame of py/rounds.py).  Runs A steps from the tape in FILE (format of c/laststage.c), takes the next time the head
   reaches a new leftmost cell as the reference, and runs on until the head again reaches a new leftmost cell in the same
   state, a multiple of 5 cells further left, with the W cells from there on equal to the reference's W cells.
   Prints the shift, the steps in between and how far right of the reference front the head went.

   Why that proves the repetition: left of the front the tape is the untouched block (10100)^m, periodic with period 5.
   If the head never goes further right than W cells right of the new front, the run from the second record sees
   exactly what the run from the first one saw, shifted, and so repeats while untouched block words are left.

   usage: frontcycle FILE A W */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 25)
static unsigned char t[N], ref[1 << 16];
static char buf[1 << 22];
int main(int argc, char **argv) {
    const char *M = "1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE";
    int T[6][2][3];
    for (int i = 0; i < 6; i++)
        for (int r = 0; r < 2; r++) {
            const char *x = M + 7 * i + 3 * r;
            if (x[2] == '-') T[i][r][2] = -1;
            else { T[i][r][0] = x[0] - '0'; T[i][r][1] = x[1] == 'R' ? 1 : -1; T[i][r][2] = x[2] - 'A'; }
        }
    FILE *f = fopen(argv[1], "r");
    long h0; char sc;
    if (argc < 4 || !f || fscanf(f, "%s %ld %c", buf, &h0, &sc) != 3) { printf("usage: frontcycle FILE A W\n"); return 1; }
    fclose(f);
    long off = N / 2 - (long)strlen(buf) / 2, h, lo;
    for (long i = 0; buf[i]; i++) t[off + i] = buf[i] - '0';
    h = lo = off + h0;
    int st = sc - 'A', W = atoi(argv[3]);
    long long A = (long long)atof(argv[2]), s = 0;
    int *q;
#define STEP { q = T[st][t[h]]; if (q[2] < 0) { printf("HALT at step %lld\n", s); return 0; } t[h] = q[0]; h += q[1]; st = q[2]; s++; }
    while (s < A) { STEP if (h < lo) lo = h; }
    while (1) { STEP if (h < lo) { lo = h; break; } }
    memcpy(ref, t + lo, W);
    int rst = st; long rlo = lo, mx = h; long long rs = s;
    while (s < rs + 100000000) {
        STEP
        if (h > mx) mx = h;
        if (h < lo) {
            lo = h;
            if (st == rst && (rlo - lo) % 5 == 0 && !memcmp(ref, t + lo, W)) {
                printf("repeat: shift %ld cells, %lld steps, head at most %ld cells right of the reference front; %s\n",
                       rlo - lo, s - rs, mx - rlo, mx - lo < W ? "window wide enough: proved" : "window too narrow");
                return 0;
            }
        }
    }
    printf("no repeat\n");
    return 0;
}
