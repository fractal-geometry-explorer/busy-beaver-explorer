// tick_finish: second phase of the tick test, fed by py/tick_two_phase.py
// reads lines "S head tape"; runs to the next right-end visit; classifies
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *M = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA";
#define N 4000000
static unsigned char t[N]; static char line[100000];
int main(int argc, char **argv) {
  long lim = argc > 1 ? atol(argv[1]) : 50000000; long n = 0, halt = 0, inV = 0, notV = 0, longr = 0, maxs = 0, shown = 0;
  char sc; int hd;
  while (scanf(" %c %d %99999s", &sc, &hd, line) == 3) {
    int L = strlen(line), off = N / 2; memset(t, 0, N);
    for (int i = 0; i < L; i++) t[off + i] = line[i] - '0';
    int h = off + hd, q = sc - 'A', hi = off + L - 1, lo = off; long s; int res = 0;
    while (hi > off && !t[hi]) hi--;
    for (s = 0; s < lim; s++) {
      int y = t[h];
      if (q == 2 && y == 0 && h > hi) { res = 1; break; }
      const char *e = M + q * 7 + y * 3;
      if (e[2] == '-') { res = 2; break; }
      t[h] = e[0] - '0'; if (t[h] && h > hi) hi = h; if (!t[h] && h == hi) { while (hi > lo && !t[hi]) hi--; } if (h < lo) lo = h;
      h += e[1] == 'R' ? 1 : -1; q = e[2] - 'A';
      if (h < 10 || h > N - 10) { res = 3; break; }
    }
    n++; if (s > maxs) maxs = s;
    if (res == 2) { halt++; if (shown++ < 12) printf("HALT after %ld: %c %d %s\n", s, sc, hd, line); }
    else if (res != 1) { longr++; if (shown++ < 12) printf("LONG: %c %d %s\n", sc, hd, line); }
    else {
      // blocks from the right: 2, 1, x ; no double zero between lo and hi
      int ok = 1, i = hi, b[3] = {0, 0, 0}, nb = 0; while (lo < hi && !t[lo]) lo++;
      for (int j = lo; j < hi; j++) if (!t[j] && !t[j + 1]) ok = 0;
      for (nb = 0; nb < 3 && i >= lo; nb++) { while (i >= lo && t[i]) { b[nb]++; i--; } i--; }
      if (nb < 3 || b[0] != 2 || b[1] != 1 || b[2] == 2 || b[2] == 3) ok = 0;
      if (ok) inV++; else { notV++; if (shown++ < 12) { printf("NOT V (%d %d %d): %c %d %s\n", b[2], b[1], b[0], sc, hd, line); } }
    }
  }
  printf("cases %ld, halts %ld, visits in V %ld, not in V %ld, unfinished %ld, longest %ld steps\n", n, halt, inV, notV, longr, maxs);
}
