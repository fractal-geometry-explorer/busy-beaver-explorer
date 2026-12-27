// One macro-step of a turn of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB (27 December 2026).
// Reads lines "S a j n a1 k1 ... an kn": the pieces of the tape from the left (a1, k1) to the one before the ending,
// then the ending 1^a 00 (10)^j 1 with the head on the blank to its right in state S (B or E).  Runs the machine until
//   CLEAN  the head reaches, for the first time since the start, the last cell of one of the pieces (a1..an) in state D:
//          everything left of it is untouched, and the proved rules left_D, enter_block, walk4, edge_* carry the
//          leftward sweep on without turning (on pieces with a even, k >= 1); the piece index is printed;
//   NEXT   the head is again on a new cell on the right, in state B or E, after it has been left of the start of the
//          ending's block: a new arrival.  The new ending and the pieces before it (all of them) are printed;
//   HALT, or OTHER (anything else, e.g. the head leaving the written part on the left).
// usage: gcc -O2 -o macro macro.c && ./macro < states
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 20000
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static unsigned char t[N];
static int put(int p, int a, int k) {
  for (int x = 0; x < a; x++) t[p++] = 1;
  p += 2;
  for (int x = 0; x < k; x++) { t[p] = 1; p += 2; }
  return p;
}
int main(void) {
  char st;
  int ea, ej, n;
  static int A[2000], K[2000], last[2000];
  while (scanf(" %c %d %d %d", &st, &ea, &ej, &n) == 4) {
    for (int i = 0; i < n; i++) if (scanf("%d %d", &A[i], &K[i]) != 2) return 1;
    memset(t, 0, N);
    int p = 200, start = p;
    for (int i = 0; i < n; i++) { p = put(p, A[i], K[i]); last[i] = p - 2; }
    int eblock = p;
    for (int y = 0; y < ea; y++) t[p++] = 1;
    p += 2;
    for (int y = 0; y < ej; y++) { t[p] = 1; p += 2; }
    t[p++] = 1;
    int s = st == 'E' ? 4 : 1, hi = p, minp = p, wentleft = 0, done = 0;
    for (long z = 0; z < 50000000 && !done; z++) {
      int r = t[p];
      if (s == 2 && !r) { printf("HALT\n"); done = 1; break; }
      t[p] = W[s][r]; p += D[s][r]; s = S[s][r];
      if (p < minp) {
        minp = p;
        if (p < eblock) wentleft = 1;
        if (s == 3)
          for (int i = 0; i < n; i++) if (p == last[i]) { printf("CLEAN %d\n", n - i); done = 1; break; }
        if (!done && p < start) { printf("OTHER left\n"); done = 1; }
      }
      if (!done && p > hi) {
        hi = p;
        if (wentleft && (s == 1 || s == 4)) {
          // new arrival: ending from the right, then the pieces from the left
          int q = hi - 2, jj = 0, aa = 0, ok = t[hi - 1] == 1 && t[hi] == 0;
          while (ok && t[q] == 0 && t[q - 1] == 1) { jj++; q -= 2; }
          if (ok && t[q] == 0 && t[q - 1] == 0) { q -= 2; while (t[q] == 1) { aa++; q--; } } else ok = 0;
          if (!ok) { printf("OTHER ending\n"); done = 1; break; }
          int i = start, m = 0, pa[2000], pk[2000], bad = 0;
          while (i <= q) {
            int a = 0, k = 0;
            while (t[i] == 1) { a++; i++; }
            if (t[i] || t[i + 1]) { bad = 1; break; }
            i += 2;
            while (i + 1 <= q && t[i] == 1 && t[i + 1] == 0) { k++; i += 2; }
            pa[m] = a; pk[m] = k; m++;
          }
          if (bad || i != q + 1) { printf("OTHER pieces\n"); done = 1; break; }
          printf("NEXT %c %d %d %d", s == 4 ? 'E' : 'B', aa, jj, m);
          for (int u = 0; u < m; u++) printf(" %d %d", pa[u], pk[u]);
          printf("\n");
          done = 1;
        }
      }
    }
    if (!done) printf("OTHER steps\n");
  }
  return 0;
}
