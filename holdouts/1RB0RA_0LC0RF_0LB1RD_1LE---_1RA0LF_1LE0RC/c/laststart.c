/* The start of the last stage: from the tape in FILE (format of c/laststage.c), or from blank tape if FILE is
   "blank", run the mirror machine 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE until the rewrite of the block has
   become the translated cycler of c/frontcycle.c: the head reaches a new leftmost cell (counted from step A on) in
   the same state as 25 cells further right, with the same 100 cells from there on, and has not gone more than 100
   cells right of the new cell since.  From then on the same steps repeat until the block is used up.
   Prints the step, the period, near misses (C reading 0 with three 1s directly left; four would halt) and the
   rightmost cell reached, relative to cell E (the right end of the block for a stand-in tape).

   usage: laststart FILE E STEPS [A] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 25)
#define W 100
#define R 1600000
static unsigned char t[N], snap[R][W];
static int sst[R];
static long long sstep[R];
static long smx[R];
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
    if (argc < 4) { printf("usage: laststart FILE E STEPS [A]\n"); return 1; }
    long off = N / 2, h = off;
    int st = 0;
    if (strcmp(argv[1], "blank")) {
        FILE *f = fopen(argv[1], "r");
        long h0; char sc;
        if (!f || fscanf(f, "%s %ld %c", buf, &h0, &sc) != 3) { printf("cannot read %s\n", argv[1]); return 1; }
        fclose(f);
        off = N / 2 - (long)strlen(buf) / 2;
        for (long i = 0; buf[i]; i++) t[off + i] = buf[i] - '0';
        h = off + h0; st = sc - 'A';
    }
    long E = off + atol(argv[2]), lo = h, hi = h, k3 = 0;
    long long S = (long long)atof(argv[3]), A = argc > 4 ? (long long)atof(argv[4]) : 0;
    for (long long s = 0; s < S; s++) {
        if (s >= A && st == 2 && t[h] == 0 && t[h - 1] && t[h - 2] && t[h - 3] && !t[h - 4]) k3++;
        int *q = T[st][t[h]];
        if (q[2] < 0) { printf("HALT at step %lld, %ld near misses\n", s, k3); return 0; }
        t[h] = q[0]; h += q[1]; st = q[2];
        if (s < A) { lo = hi = h; continue; }
        if (h > hi) hi = h;
        long i0 = E - lo;
        for (long j = i0 - 25; j <= i0; j++)
            if (j >= 0 && j < R && h > smx[j]) smx[j] = h;
        if (h < lo) {
            lo = h;
            long i = E - lo;
            if (i < 0 || i >= R) continue;
            memcpy(snap[i], t + lo, W); sst[i] = st; sstep[i] = s; smx[i] = h;
            if (i >= 25 && sstep[i - 25] && sst[i - 25] == st && !memcmp(snap[i - 25], t + lo, W) && smx[i - 25] - lo < W) {
                printf("front repeats from step %lld (period %lld steps, 25 cells), %ld near misses, rightmost cell %ld\n",
                       sstep[i - 25], s - sstep[i - 25], k3, hi - E);
                return 0;
            }
        }
    }
    printf("no repeat in %lld steps, %ld near misses, cells %ld..%ld\n", S, k3, lo - E, hi - E);
    return 0;
}
