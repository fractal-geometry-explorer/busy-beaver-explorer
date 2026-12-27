// The small pieces of the bulk of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB (27 December 2026).
// At every completed rightward sweep after step FROM (the last new cell on the right before the next new cell on the
// left; then the tape is P1 ... Pn 1 00 1, Pi = 1^a 00 (10)^k): every piece (a, 1) with a other than 4, with its
// place counted from the right end, and the pieces (a, k), k <= KMAX, that occur more than DEPTH pieces from the end.
// usage: gcc -O2 -o bulklaw bulklaw.c && ./bulklaw 10000000000 100000000 20 8      (about a minute)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 22)
static unsigned char t[N], cp[N];
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static int pa[400000], pk[400000];
static long H[100][100], odd1[100];
static int maxdepth1 = 0;
int main(int argc, char **argv) {
  if (argc < 5) return 1;
  long long max = atoll(argv[1]), from = atoll(argv[2]);
  int depth = atoi(argv[3]), kmax = atoi(argv[4]);
  int p = N / 2, s = 0, lo = p, hi = p, side = 0, clo = 0, chi = 0;
  long long n = 0, rounds = 0, pieces = 0;
  while (n < max) {
    int r = t[p];
    if (s == 2 && r == 0) { printf("HALT at step %lld\n", n); return 0; }
    t[p] = W[s][r]; p += D[s][r]; s = S[s][r]; n++;
    if (p > hi) {
      hi = p; side = 1;
      if (n >= from) { memcpy(cp + lo, t + lo, hi - lo); clo = lo; chi = hi; }
    } else if (p < lo) {
      lo = p;
      if (side == 1 && n >= from && chi - clo > 2000) {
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
        for (int q = 1; q < np - 1; q++) {
          if (pk[q] == 1 && pa[q] != 4) {
            odd1[pa[q] < 99 ? pa[q] : 99]++;
            if (np - q > maxdepth1) maxdepth1 = np - q;
          }
          if (q < np - depth) { H[pa[q] < 99 ? pa[q] : 99][pk[q] < 99 ? pk[q] : 99]++; pieces++; }
        }
      }
      side = -1;
    }
  }
  printf("steps %lld, completed rightward sweeps after step %lld: %lld\n", n, from, rounds);
  for (int a = 0; a < 100; a++)
    if (odd1[a]) printf("pieces (%d, 1): %ld\n", a, odd1[a]);
  printf("all of them within %d pieces of the right end\n", maxdepth1);
  printf("pieces more than %d from the right end: %lld; the values of a that occur, by k:\n", depth, pieces);
  for (int k = 0; k <= kmax; k++) {
    printf("k = %d:", k);
    for (int a = 0; a < 100; a++) if (H[a][k]) printf(" %d", a);
    printf("\n");
  }
  return 0;
}
