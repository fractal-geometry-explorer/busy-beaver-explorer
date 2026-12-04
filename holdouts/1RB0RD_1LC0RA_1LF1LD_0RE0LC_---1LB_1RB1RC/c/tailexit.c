/* The next end event of the counter 1^n t, for a fixed tail t, by the carry stream.

   A sweep is one carry into digit x1 in state a. Digit by digit, the carries that pass a prefix of the counter form
   a stream of states (a, b, c); a digit is a two-state transducer on that stream (its value is its state):
       value 0: a -> (stop, value 1)   b -> (a, value 1)   c -> (c, value 0)
       value 1: a -> (b, value 0)      b -> (c, value 0)   c -> (a, value 1)
   The stream into the tail after n ones is computed from a^M (M sweeps) through n digits 1; the tail is then fed
   that stream and the first carry that passes all of it gives the state at the last cell (a: extension,
   b: conversion, c: halt, the last cell being 1 after every event), and C, the number of carries of the stream
   that the tail absorbs first. The stream shrinks by about 1.2 per digit 1, so M bounds the reachable n.

   usage: tailexit M NMAX TAIL       e.g.  tailexit 3000000000 43 00000011001000011100000011100111111111001001000000001111001001
   (that TAIL is 0 marks 1 of 1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC after its conversion at sweep 410,976) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int ND[2][3] = {{1, 1, 0}, {0, 0, 1}};
static const int OUT[2][3] = {{-1, 0, 2}, {1, 2, 0}};
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: tailexit M NMAX TAIL\n"); return 1; }
    long M = atol(argv[1]); int nmax = atoi(argv[2]); const char *t = argv[3]; int tl = strlen(t);
    unsigned char *s = calloc(M, 1); long len = M; int *dig = malloc(sizeof(int) * tl);
    if (!s || !dig) { fprintf(stderr, "out of memory\n"); return 1; }
    for (int n = 0; n <= nmax; n++) {
        if (n > 0) {                                   /* one more digit 1 in front of the tail */
            int d = 1; long j = 0;
            for (long i = 0; i < len; i++) { int q = s[i], o = OUT[d][q]; d = ND[d][q]; if (o >= 0) s[j++] = (unsigned char)o; }
            len = j;
        }
        for (int i = 0; i < tl; i++) dig[i] = t[i] - '0';
        long idx = -1; int ex = -1;
        for (long i = 0; i < len && idx < 0; i++) {
            int q = s[i], k;
            for (k = 0; k < tl; k++) { int d = dig[k], o = OUT[d][q]; dig[k] = ND[d][q]; if (o < 0) break; q = o; }
            if (k == tl) { idx = i; ex = q; }
        }
        if (idx < 0) printf("n=%d stream %ld: no exit within the stream (C > %ld)\n", n, len, len);
        else printf("n=%d stream %ld: C=%ld exit=%c (%s)\n", n, len, idx, "abc"[ex],
                    ex == 0 ? "extension" : ex == 1 ? "conversion" : "halt");
        fflush(stdout);
    }
    return 0;
}
