/* Runs the mirror machine 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE (the frame of py/rounds.py: block left, wall
   right) from a tape in a file and counts near misses of the halting pattern.  In this frame the pattern is state C
   reading a 0 with four 1s directly on its left (the mirror of "A reads a 0 with four 1s on its right").

   input file: the tape as 0/1 characters, then a line "head state" (head = index into the tape, state A..F)
   usage: laststage FILE STEPS [OUT]     prints steps, the counts of 3, 4 and 5 ones, the span of the head;
                                         OUT gets the visited part of the tape and "head state leftmost"  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 25)
static unsigned char t[N];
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
    if (!f || fscanf(f, "%s %ld %c", buf, &h0, &sc) != 3) { printf("bad input\n"); return 1; }
    fclose(f);
    long off = N / 2 - (long)strlen(buf) / 2, h, lo, hi;
    for (long i = 0; buf[i]; i++) t[off + i] = buf[i] - '0';
    h = lo = hi = off + h0;
    int st = sc - 'A';
    long long mx = (long long)atof(argv[2]), cnt[8] = {0}, s;
    for (s = 0; s < mx; s++) {
        int r = t[h];
        if (st == 2 && r == 0) { int k = 0; while (k < 6 && t[h - 1 - k]) k++; cnt[k]++; }
        int *a = T[st][r];
        if (a[2] < 0) { printf("HALT %lld\n", s); break; }
        t[h] = a[0]; h += a[1]; st = a[2];
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        if (h < 4 || h > N - 4) { printf("ROOM\n"); break; }
    }
    if (argc > 3) {
        FILE *o = fopen(argv[3], "w");
        for (long i = lo - 2; i <= hi + 2; i++) fputc("01"[t[i]], o);
        fprintf(o, "\n%ld %c %ld\n", h - lo + 2, "ABCDEF"[st], lo - off);
        fclose(o);
    }
    printf("steps %lld k3 %lld k4 %lld k5 %lld span %ld %ld\n", s, cnt[3], cnt[4], cnt[5], lo - off, hi - off);
    return 0;
}
