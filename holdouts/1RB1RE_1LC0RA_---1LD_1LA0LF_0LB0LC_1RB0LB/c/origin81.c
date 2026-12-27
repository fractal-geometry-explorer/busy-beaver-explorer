// Where the (8, 1) pieces of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB come from (27 December 2026).
// At every completed rightward sweep (tapes of 500 cells or more) each piece (8, 1) is found, and the pieces of the
// previous completed rightward sweep are read from 30 cells left of the start of the piece before it.  Prints, for each
// (8, 1), its place from the right end and the first piece (a, 1) other than (4, 1), or (a, 2), in that stretch of the
// previous list, with its place in the stretch; then the totals.
// usage: gcc -O2 -o origin81 origin81.c && ./origin81 10000000000      (1 min)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 22)
#define MP 400000
static unsigned char t[N], cR[N], cRp[N];
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static int pa[MP], pk[MP], ps[MP], qa[MP], qk[MP], qs[MP];
static int parse(const unsigned char *c, int lo, int hi, int *A, int *K, int *P) {
  int i = lo, np = 0;
  while (c[i] == 0) i++;
  while (i < hi - 4 && np < MP - 1) {
    int a = 0, k = 0, s0 = i;
    while (c[i] == 1) { a++; i++; }
    if (c[i] || c[i + 1]) break;
    i += 2;
    while (i + 1 < hi && c[i] == 1 && c[i + 1] == 0) { k++; i += 2; }
    A[np] = a; K[np] = k; P[np] = s0; np++;
  }
  return np;
}
int main(int argc, char **argv) {
  long long max = argc > 1 ? atoll(argv[1]) : 10000000000LL, n = 0;
  int p = N / 2, s = 0, lo = p, hi = p, side = 0, Rlo = 0, Rhi = 0, Plo = 0, Phi = 0, have_prev = 0;
  long events = 0, from21 = 0, from81 = 0, other = 0, none = 0, near = 0;
  while (n < max) {
    int r = t[p];
    if (s == 2 && !r) { printf("HALT at step %lld\n", n); return 0; }
    t[p] = W[s][r]; p += D[s][r]; s = S[s][r]; n++;
    if (p > hi) { hi = p; side = 1; memcpy(cR + lo, t + lo, hi - lo + 1); Rlo = lo; Rhi = hi; }
    else if (p < lo) {
      lo = p;
      if (side == 1 && Rhi - Rlo > 500) {
        int np = parse(cR, Rlo, Rhi, pa, pk, ps);
        int m = have_prev ? parse(cRp, Plo, Phi, qa, qk, qs) : 0;
        for (int q = 1; q < np - 1; q++) {
          if (!(pa[q] == 8 && pk[q] == 1) || !have_prev) continue;
          events++;
          int from = ps[q - 1] - 30, u = 0, place = 0, found = -1;
          while (u < m && qs[u] < from) u++;
          for (; u < m; u++, place++)
            if ((qk[u] == 1 && qa[u] != 4) || qk[u] == 2) { found = u; break; }
          printf("step %lld: (8, 1) at %d from the end; previous list from there:", n, np - q);
          if (found < 0) { printf(" no such piece\n"); none++; continue; }
          printf(" (%d, %d) at place %d\n", qa[found], qk[found], place + 1);
          if (place + 1 <= 3) near++;
          if (qa[found] == 2 && qk[found] == 1) from21++;
          else if (qa[found] == 8 && qk[found] == 1) from81++;
          else other++;
        }
        memcpy(cRp + Rlo, cR + Rlo, Rhi - Rlo + 1); Plo = Rlo; Phi = Rhi; have_prev = 1;
      }
      side = -1;
    }
  }
  printf("steps %lld: %ld pieces (8, 1); in the previous list from 30 cells before them the first bad piece is (2, 1) for"
         " %ld, (8, 1) for %ld, another for %ld, none for %ld; within the first 3 places for %ld\n", n, events, from21,
         from81, other, none, near);
  return 0;
}
