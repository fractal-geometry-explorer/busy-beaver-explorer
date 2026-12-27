/* evsnap: the whole tape at the moments the head arrives at an end of the visited cells.
 *
 *   evsnap MACHINE STEPS FIRST LAST [GAP] [MAXBYTES]
 *
 * An event on side L (R) is a step after which the head stands on the leftmost (rightmost) visited cell, records
 * included, provided that since the last event on that side the head has been at least GAP cells (default 4) away
 * from that end.  Events are numbered from 1 over both sides together; events FIRST..LAST are printed as one line
 *   "EV n side step state headoffset width cells"
 * (cells from the leftmost to the rightmost visited cell as 0/1, headoffset counted from the left).  The run stops
 * after LAST, at STEPS, at a halt ("HALT step"), or once MAXBYTES (default 4e8) of cells have been printed; the last
 * line is always "END events steps".  Steps follow the bbchallenge count.  Called by ruledraft.py: once with
 * FIRST = LAST = 10^18 to count events, then for the events it reads.
 *
 * With the environment variable WORDS=w1,w2,... (cells, at most 16 words of at most 32 cells) the cells are printed
 * as tokens instead, read from the left: at each cell the longest word that occurs there at least twice in a row is
 * written w^k (named a, b, ... in the order given), and a cell no such word starts is written as itself, literal
 * cells run together ("a^12 0110 b^3").  EVERY=k prints only every k-th event (events are still numbered).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N (1LL << 27)

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: evsnap MACHINE STEPS FIRST LAST [GAP] [MAXBYTES]\n"); return 2; }
    const char *m = argv[1];
    long long T = (long long)atof(argv[2]), e0 = atoll(argv[3]), e1 = atoll(argv[4]);
    long long gap = argc > 5 ? atoll(argv[5]) : 4;
    double maxb = argc > 6 ? atof(argv[6]) : 4e8;
    int ns = (int)(strlen(m) + 1) / 7, W[8][2], D[8][2], NX[8][2];
    for (int s = 0; s < ns; s++)
        for (int r = 0; r < 2; r++) {
            const char *c = m + s * 7 + r * 3;
            if (c[2] < 'A' || c[2] >= 'A' + ns) { NX[s][r] = -1; W[s][r] = 0; D[s][r] = 0; }
            else { W[s][r] = c[0] - '0'; D[s][r] = c[1] == 'R' ? 1 : -1; NX[s][r] = c[2] - 'A'; }
        }
    static char wd[16][33]; int wl[16], nw = 0;
    const char *ws = getenv("WORDS");
    if (ws && *ws) {
        const char *p = ws;
        while (*p && nw < 16) {
            int l = 0;
            while (*p && *p != ',' && l < 32) wd[nw][l++] = *p++ - '0';
            wl[nw++] = l;
            if (*p == ',') p++;
        }
    }
    int ord[16]; for (int i = 0; i < nw; i++) ord[i] = i;
    for (int i = 0; i < nw; i++) for (int j = i + 1; j < nw; j++) if (wl[ord[j]] > wl[ord[i]]) { int x = ord[i]; ord[i] = ord[j]; ord[j] = x; }
    long long every = getenv("EVERY") ? atoll(getenv("EVERY")) : 1;
    unsigned char *tp = calloc(N, 1);
    long long h = N / 2, lo = h, hi = h, nev = 0, t;
    long long farL = 1 << 30, farR = 1 << 30;   /* the largest distance from each end since its last event */
    double bytes = 0; int st = 0;
    for (t = 0; t < T; t++) {
        int r = tp[h], nx = NX[st][r];
        if (nx < 0) { printf("HALT %lld\n", t + 1); break; }
        tp[h] = W[st][r]; h += D[st][r]; st = nx;
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        if (h <= 16 || h >= N - 16) { printf("TAPEFULL %lld\n", t + 1); break; }
        if (h - lo > farL) farL = h - lo;
        if (hi - h > farR) farR = hi - h;
        int side = -1;
        if (h == lo && farL >= gap) side = 0;
        else if (h == hi && farR >= gap) side = 1;
        if (side < 0) continue;
        if (side == 0) farL = 0; else farR = 0;
        nev++;
        if (nev >= e0 && nev <= e1 && (nev - e0) % every == 0) {
            printf("EV %lld %c %lld %c %lld %lld ", nev, side ? 'R' : 'L', t + 1, 'A' + st, h - lo, hi - lo + 1);
            if (!nw) {
                for (long long k = lo; k <= hi; k++) putchar('0' + tp[k]);
                bytes += (double)(hi - lo + 1);
            } else {
                long long k = lo; int inlit = 0, first = 1;
                while (k <= hi) {
                    int hit = -1; long long reps = 0;
                    for (int oi = 0; oi < nw && hit < 0; oi++) {
                        int w = ord[oi], l = wl[w]; long long r = 0, x = k;
                        while (x + l - 1 <= hi) {
                            int ok = 1;
                            for (int c = 0; c < l; c++) if (tp[x + c] != wd[w][c]) { ok = 0; break; }
                            if (!ok) break;
                            r++; x += l;
                        }
                        if (r >= 2) { hit = w; reps = r; }
                    }
                    if (hit >= 0) {
                        printf(first ? "%c^%lld" : " %c^%lld", 'a' + hit, reps);
                        bytes += 8; first = 0; inlit = 0;
                        k += reps * wl[hit];
                    } else {
                        if (!inlit) { if (!first) putchar(' '); inlit = 1; first = 0; }
                        putchar('0' + tp[k]); bytes += 1; k++;
                    }
                }
            }
            putchar('\n');
            if (bytes > maxb) { t++; break; }
        }
        if (nev >= e1) { t++; break; }
    }
    printf("END %lld %lld\n", nev, t);
    return 0;
}
