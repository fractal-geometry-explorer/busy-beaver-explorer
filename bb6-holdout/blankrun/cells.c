/* cells: follow a machine cell by cell and the mark model (fast.h) round by round, and compare every round start.

   Three machines run this table from blank tape (../lean/BB6/Starts.lean); for each, LABEL is the state that plays E, MIRROR is
   -1 if it runs in the mirror, and W0 is the width of the first clean tape on its way, where the comparison starts:
     1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE  E  1 10
     1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE  E -1  6
     1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---  D -1  8

   usage: cells MACHINE LABEL MIRROR W0 STEPS */
#include <stdio.h>
#include <stdlib.h>
#include "fast.h"

#define D 65536
static unsigned char t[2 * D];
static ll rt[4096], rp[4096];

/* the marks of the tape whose leftmost 1 is cell o and whose width is w: runs of two or three equal cells */
static int read_marks(int o, ll w) {
    int k = 0;
    for (ll i = 0; i < w;) {
        ll j = i;
        while (j < w && t[o + j] == t[o + i]) j++;
        if (j - i > 1) {
            rt[k] = j - i == 2 ? (t[o + i] ? tM : tW) : j - i == 3 ? (t[o + i] ? tB : tG) : 9;
            rp[k++] = i;
        }
        i = j;
    }
    return k;
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: cells MACHINE LABEL MIRROR W0 STEPS\n"); return 2; }
    const char *tm = argv[1];
    int label = argv[2][0] - 'A', mirror = atoi(argv[3]);
    ll w0 = atoll(argv[4]);
    long long N = atoll(argv[5]), n = 0, agree = 0;
    int w[12], mv[12], st[12];
    for (int i = 0; i < 12; i++) {
        const char *q = tm + i / 2 * 7 + i % 2 * 3;
        w[i] = q[0] == '-' ? -1 : q[0] - '0'; mv[i] = q[1] == 'R' ? mirror : -mirror; st[i] = q[2] - 'A';
    }
    int h = D, s = 0, lo = D, hi = D, on = 0;
    for (; n < N; n++) {
        /* a round start: 1 0 0 0 with only blank cells to its left, the head on the last of the three 0s */
        if (s == label && !t[h] && !t[h - 1] && !t[h - 2] && t[h - 3]) {
            int o = h - 3, e = hi;
            while (lo < o && !t[lo]) lo++;
            if (lo >= o) {
                while (!t[e]) e--;
                ll width = e - o + 1;
                int k = read_marks(o, width);
                if (!on) {
                    if (width == w0 && k == 2 && rt[1] == tM && rp[1] == w0 - 2) {
                        on = 1; set_start(w0); add_mark(tG, 1); add_mark(tM, w0 - 2);
                        printf("clean tape of width %lld at step %lld\n", (long long)w0, n);
                    }
                } else {
                    do_round();
                    int same = !halted && !bad && k == nm && width == realW();
                    for (int i = 0; i < k && same; i++) same = rt[i] == MT(i) && rp[i] == realP(i);
                    if (!same) { printf("DIFFERENT at step %lld (model halted %d, bad %d)\n", n, halted, bad); return 1; }
                    agree++;
                }
            }
        }
        int q = 2 * s + t[h];
        if (w[q] < 0) { printf("the machine halts at step %lld\n", n + 1); return 0; }
        t[h] = (unsigned char)w[q];
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        h += mv[q]; s = st[q];
        if (h < 4 || h > 2 * D - 4) { printf("tape too short\n"); return 1; }
    }
    printf("%s: %lld steps, %lld round starts agree, width %lld\n", tm, N, agree, (long long)realW());
    return 0;
}
