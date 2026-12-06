/* psnap: direct run from blank tape that prints the tape at sample points, for tools/particles/particles.py.
 *
 *   psnap MACHINE MAX_STEPS STATE SIDE MAXONES READ EVERY FROM MAXFRAMES
 *
 * A sample point: the machine is in STATE (A..F), reads READ (0, 1, or x for either), and the number of 1s strictly
 * on the SIDE (L or R) of the head is at most MAXONES (0: the head is at that end of the written tape); MAXONES = -1
 * instead asks for the head to be on the leftmost (L) or rightmost (R) cell visited so far.  Every
 * EVERY-th sample point at or after step FROM is printed, at most MAXFRAMES of them, as one line
 *
 *   STEPS HEAD LO CELLS
 *
 * HEAD and LO are absolute positions (the start cell is 0), CELLS the cells from the leftmost to the rightmost 1
 * (or the head, whichever is further out).  Steps follow the bbchallenge count.  Ends with "HALT STEPS" or
 * "END STEPS".
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 10) { fprintf(stderr, "usage: psnap MACHINE MAX_STEPS STATE L|R MAXONES 0|1|x EVERY FROM MAXFRAMES\n"); return 1; }
    const char *M = argv[1];
    long long max = (long long)atof(argv[2]);
    int qs = argv[3][0] - 'A', side = argv[4][0] == 'R', maxones = atoi(argv[5]);
    int rd = argv[6][0] == 'x' ? -1 : argv[6][0] - '0';
    long long every = atoll(argv[7]), from = (long long)atof(argv[8]), maxf = atoll(argv[9]);
    int ns = (int)(strlen(M) + 1) / 7, wr[8][2], dr[8][2], nx[8][2];
    for (int s = 0; s < ns; s++) for (int y = 0; y < 2; y++) {
        const char *t = M + 7 * s + 3 * y;
        if (t[2] < 'A' || t[2] >= 'A' + ns) nx[s][y] = -1;
        else { wr[s][y] = t[0] - '0'; dr[s][y] = t[1] == 'R' ? 1 : -1; nx[s][y] = t[2] - 'A'; }
    }
    long long W = 1LL << 26;
    unsigned char *tp = calloc(W, 1);
    long long h = W / 2, lo = h, hi = h, ones = 0, left = 0, nsamp = 0, nout = 0, k = 0;
    int st = 0;
    while (k < max) {
        int y = tp[h];
        if (st == qs && (rd < 0 || y == rd)) {
            long long right = ones - left - y;
            if (maxones < 0 ? (side ? h == hi : h == lo) : (side ? right : left) <= maxones) {
                if (k >= from && nsamp++ % every == 0) {
                    long long a = lo, b = hi;
                    while (a < h && !tp[a]) a++;
                    while (b > h && !tp[b]) b--;
                    printf("%lld %lld %lld ", k, h - W / 2, a - W / 2);
                    for (long long i = a; i <= b; i++) putchar('0' + tp[i]);
                    putchar('\n');
                    if (++nout >= maxf) { printf("END %lld\n", k); return 0; }
                }
            }
        }
        int n = nx[st][y];
        if (n < 0) { printf("HALT %lld\n", k + 1); return 0; }
        ones += wr[st][y] - y;
        tp[h] = wr[st][y];
        if (dr[st][y] > 0) { h++; left += tp[h - 1]; } else { h--; left -= tp[h]; }
        st = n; k++;
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        if (h <= 1 || h >= W - 2) { printf("EDGE %lld\n", k); return 0; }
    }
    printf("END %lld\n", k);
    return 0;
}
