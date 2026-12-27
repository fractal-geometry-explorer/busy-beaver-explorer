// The inside-halt pattern of c/defect4.c on the run of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB (27 December 2026).
// At every completed rightward sweep (tapes of 500 cells or more) the pieces are read and searched for
//     (a, 1) with a other than 2 and 4, then only passable pieces (a = 2 mod 4, or (4, 1)), then (a', 1), a' = 2 mod 4.
// Each occurrence is printed with the last 14 pieces; also counted: the same with exactly one stopper between, and, per
// sweep, the weaker condition of c/defect4.c, how many pieces are outside I0 (the first and the last two pieces are not counted) and the deepest of them.
// usage: gcc -O2 -o danger danger.c && ./danger 10000000000      (1 min)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 22)
static unsigned char t[N], cp[N];
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static int pa[400000], pk[400000];
static int leftbad(int a, int k) { return k == 1 && a != 2 && a != 4; }
static int rightbad(int a, int k) { return k == 1 && a % 4 == 2; }
static int passable(int a, int k) { return a % 4 == 2 || (a == 4 && k == 1); }
static int I0(int a, int k) { return a % 2 == 0 && a >= 2 && k >= 1 && k != 2 && k != 4 && (k != 1 || a == 4); }
static long long nbad[64], deepest[64], weak = 0;
int main(int argc, char **argv) {
  long long max = argc > 1 ? atoll(argv[1]) : 10000000000LL;
  int p = N / 2, s = 0, lo = p, hi = p, side = 0, clo = 0, chi = 0;
  long long n = 0, rounds = 0, found = 0, near1 = 0, lefts = 0;
  while (n < max) {
    int r = t[p];
    if (s == 2 && r == 0) { printf("HALT at step %lld\n", n); return 0; }
    t[p] = W[s][r]; p += D[s][r]; s = S[s][r]; n++;
    if (p > hi) { hi = p; side = 1; memcpy(cp + lo, t + lo, hi - lo); clo = lo; chi = hi; }
    else if (p < lo) {
      lo = p;
      if (side == 1 && chi - clo > 500) {
        rounds++;
        int i = clo, np = 0;
        while (cp[i] == 0) i++;
        while (i < chi - 4) {
          int a = 0, k = 0;
          while (cp[i] == 1) { a++; i++; }
          if (cp[i] || cp[i + 1]) break;
          i += 2;
          while (i + 1 < chi && cp[i] == 1 && cp[i + 1] == 0) { k++; i += 2; }
          pa[np] = a; pk[np] = k; np++;
        }
        int nb = 0, dp = 0;
        for (int q = 1; q < np - 2; q++)
          if (!I0(pa[q], pk[q])) { nb++; if (np - q > dp) dp = np - q; }
        nbad[nb < 63 ? nb : 63]++; deepest[dp < 63 ? dp : 63]++;
        int w1 = -1, w2 = 0;  // the weaker condition: (a, 1), a not 2 or 4, and another (a', 1), a' = 2 mod 4
        for (int q = 0; q < np - 1; q++) if (leftbad(pa[q], pk[q])) w1 = q;
        if (w1 >= 0) for (int q = 0; q < np - 1; q++) if (q != w1 && rightbad(pa[q], pk[q])) w2 = 1;
        weak += w2;
        for (int q = 0; q < np - 1; q++) {
          if (!leftbad(pa[q], pk[q])) continue;
          lefts++;
          int stops = 0;
          for (int j = q + 1; j < np - 1; j++) {
            if (rightbad(pa[j], pk[j])) {
              if (stops == 0) {
                found++;
                printf("round %lld, step %lld: (%d, 1) at %d from the right end, (%d, 1) at %d; last pieces:", rounds, n,
                       pa[q], np - q, pa[j], np - j);
                for (int u = np - 14 > 0 ? np - 14 : 0; u < np; u++) printf(" (%d,%d)", pa[u], pk[u]);
                printf("\n");
              } else near1++;
              break;
            }
            if (!passable(pa[j], pk[j]) && ++stops > 1) break;
          }
        }
      }
      side = -1;
    }
  }
  printf("steps %lld, completed rightward sweeps %lld: pieces (a, 1) with a not 2 or 4: %lld; the pattern: %lld; the same"
         " with one stopper between: %lld\n", n, rounds, lefts, found, near1);
  printf("sweeps with the weaker condition (two pieces (a, 1), (a', 1), a not 2 or 4, a' = 2 mod 4): %lld\n", weak);
  printf("sweeps by number of pieces outside I0:");
  for (int i = 0; i < 64; i++) if (nbad[i]) printf(" %d:%lld", i, nbad[i]);
  printf("\nsweeps by the depth from the right end of the deepest such piece (0: none):");
  for (int i = 0; i < 64; i++) if (deepest[i]) printf(" %d:%lld", i, deepest[i]);
  printf("\n");
  return 0;
}
