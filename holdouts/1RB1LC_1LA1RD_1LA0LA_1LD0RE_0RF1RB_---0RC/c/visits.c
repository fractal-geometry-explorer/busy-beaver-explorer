/* Right-end visits of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC.
 * Plain simulation from blank tape.  Each time the head steps onto a cell right of everything visited, print
 *   VISIT step state@cell : the 0-cells where the last rightward sweep crossed a separator, nearest first
 *                           (e = crossed in state E, d = in state D)
 *   PRE   the last BACK cells of the tape when that sweep came within BACK cells of the right end (lower case
 *         letter = head state, in front of the cell it reads)
 *   POST  the same window when the head next leaves it to the left.
 * usage: visits STEPS [BACK=70]      (8e10 steps take about 4 minutes and give 20 sweeps, 27 new cells)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 8000
#define K 4096
static unsigned char tp[N], snap[N];
static const char *M = "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC";
static int W[6][2], D[6][2], T[6][2], ep[K];
static char et[K];
static void raw(unsigned char *a, int from, int to, int pos, int st) {
    for (int i = from; i <= to; i++) { if (i == pos) putchar('a' + st); putchar('0' + a[i]); }
}
int main(int c, char **v) {
    if (c < 2) { fprintf(stderr, "usage: visits STEPS [BACK]\n"); return 2; }
    unsigned long long lim = strtoull(v[1], 0, 10), t = 0, st_t = 0, en = 0;
    int back = c > 2 ? atoi(v[2]) : 70, lo = N / 2, hi = N / 2, pos = N / 2, st = 0, shi = 0, spos = 0, sst = 0, pend = 0;
    for (int s = 0; s < 6; s++) for (int x = 0; x < 2; x++) {
        const char *p = M + s * 7 + x * 3;
        if (p[0] == '-') { T[s][x] = -1; continue; }
        W[s][x] = p[0] - '0'; D[s][x] = p[1] == 'R' ? 1 : -1; T[s][x] = p[2] - 'A';
    }
    while (t < lim) {
        int x = tp[pos];
        if (T[st][x] < 0) { printf("HALT %llu\n", t); return 0; }
        if (x == 0 && (st == 3 || st == 4)) { ep[en % K] = pos - N / 2; et[en % K] = st == 3 ? 'd' : 'e'; en++; }
        tp[pos] = W[st][x]; int d = D[st][x]; st = T[st][x]; pos += d; t++;
        if (pos < lo) lo = pos;
        if (d == 1 && pos == hi - back) { memcpy(snap + lo, tp + lo, hi - lo + 1); shi = hi; spos = pos; sst = st; st_t = t; }
        if (pend && pos == hi - back && d == -1) { printf("POST %llu ", t); raw(tp, hi - back, hi, pos, st); printf("\n"); pend = 0; }
        if (pos > hi) {
            hi = pos;
            if (hi >= N - 2) { fprintf(stderr, "tape too small\n"); return 1; }
            printf("VISIT %llu %c@%d :", t, 'A' + st, pos - N / 2);
            int last = 1 << 30;
            for (long long i = (long long)en - 1; i >= 0 && i > (long long)en - K; i--) {
                if (ep[i % K] > last) break;
                last = ep[i % K]; printf(" %c%d", et[i % K], ep[i % K]);
            }
            printf("\nPRE %llu ", st_t); raw(snap, shi - back < lo ? lo : shi - back, shi, spos, sst); printf("\n");
            pend = 1; fflush(stdout);
        }
    }
    return 0;
}
