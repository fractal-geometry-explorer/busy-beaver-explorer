// Which bad pieces one turn of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB can leave (27 December 2026).
// For each distinct real ending (state, a, j) of arrivals.txt (c/arrivals.c) and every list of L pieces from the small
// pieces of I0 (a <= AM, k <= KM), plus (2, 1) when EXTRA = 1: the tape is 10 fixed pieces in I0, the L pieces, the
// ending 1^a 00 (10)^j 1 with the head on the blank to its right in that state.  The machine runs one full round (the
// turn, the leftward sweep, the turn at the left end, the rightward sweep) until the next new cell on the right after a
// new cell on the left.  Then the pieces are read again, and every piece outside I0 with a even (the first 3 and the
// last are skipped) is counted, with its place from the right end; also the largest number on one tape, and halts.
// usage: gcc -O2 -o turnleave turnleave.c && ./turnleave L AM KM EXTRA < arrivals.txt      (L = 3: about 5 min)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 40000
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static unsigned char t[N];
static int EA[200], EJ[200], ES[200], NE, PA[256], PK[256], NP, A[4000], K[4000];
static long cnt[64][32], depth[64], most[16];
static int I0(int a, int k) { return a % 2 == 0 && a >= 2 && k >= 1 && k != 2 && k != 4 && (k != 1 || a == 4); }
static int put(int p, int a, int k) {
  for (int x = 0; x < a; x++) t[p++] = 1;
  p += 2;
  for (int x = 0; x < k; x++) { t[p] = 1; p += 2; }
  return p;
}
int main(int argc, char **argv) {
  if (argc < 5) return 1;
  int L = atoi(argv[1]), AM = atoi(argv[2]), KM = atoi(argv[3]), extra = atoi(argv[4]);
  static const int fixed[10][2] = {{8, 3}, {6, 5}, {4, 1}, {12, 7}, {4, 3}, {10, 5}, {4, 1}, {8, 6}, {6, 3}, {16, 9}};
  char st, line[4096];
  int a, j;
  while (fgets(line, sizeof line, stdin)) {
    if (sscanf(line, " %c %d %d", &st, &a, &j) != 3 || (st != 'B' && st != 'E')) continue;
    int seen = 0;
    for (int e = 0; e < NE; e++) if (EA[e] == a && EJ[e] == j && ES[e] == st - 'A') seen = 1;
    if (!seen && NE < 200) { EA[NE] = a; EJ[NE] = j; ES[NE] = st - 'A'; NE++; }
  }
  for (int x = 2; x <= AM; x += 2)
    for (int k = 1; k <= KM; k++)
      if (I0(x, k) || (extra && k == 1 && x == 2)) { PA[NP] = x; PK[NP] = k; NP++; }
  long rounds = 0, halts = 0, undecided = 0, clean = 0;
  for (int e = 0; e < NE; e++) {
    int idx[16] = {0};
    for (;;) {
      memset(t, 0, N);
      int p = N / 2 - 2000;
      for (int q = 0; q < 10; q++) p = put(p, fixed[q][0], fixed[q][1]);
      for (int q = 0; q < L; q++) p = put(p, PA[idx[q]], PK[idx[q]]);
      for (int y = 0; y < EA[e]; y++) t[p++] = 1;
      p += 2;
      for (int y = 0; y < EJ[e]; y++) { t[p] = 1; p += 2; }
      t[p++] = 1;
      int s = ES[e], lo = N / 2 - 2000, hi = p, left = 0, done = 0;
      rounds++;
      for (long z = 0; z < 100000000; z++) {
        int r = t[p];
        if (s == 2 && !r) { halts++; done = 2; break; }
        t[p] = W[s][r]; p += D[s][r]; s = S[s][r];
        if (p < lo) { lo = p; left = 1; }
        else if (p > hi) { hi = p; if (left) { done = 1; break; } }
      }
      if (!done) undecided++;
      if (done == 1) {
        int i = lo, n = 0;
        while (t[i] == 0) i++;
        while (i < hi - 4 && n < 4000) {
          int aa = 0, kk = 0;
          while (t[i] == 1) { aa++; i++; }
          if (t[i] || t[i + 1]) break;
          i += 2;
          while (i + 1 < hi && t[i] == 1 && t[i + 1] == 0) { kk++; i += 2; }
          A[n] = aa; K[n] = kk; n++;
        }
        int nb = 0;
        for (int q = 3; q < n - 1; q++)
          if (A[q] % 2 == 0 && !I0(A[q], K[q])) {
            nb++;
            cnt[A[q] < 63 ? A[q] : 63][K[q] < 31 ? K[q] : 31]++;
            depth[n - q < 63 ? n - q : 63]++;
          }
        most[nb < 15 ? nb : 15]++;
        if (!nb) clean++;
      }
      int q = L - 1;
      while (q >= 0 && ++idx[q] == NP) idx[q--] = 0;
      if (q < 0) break;
    }
  }
  printf("%d endings, %d pieces, lists of %d: %ld rounds, %ld halts, %ld undecided, %ld with no bad piece left\n", NE, NP,
         L, rounds, halts, undecided, clean);
  printf("bad pieces left:");
  for (int x = 0; x < 64; x++) for (int y = 0; y < 32; y++) if (cnt[x][y]) printf(" (%d,%d):%ld", x, y, cnt[x][y]);
  printf("\nby place from the right end:");
  for (int x = 0; x < 64; x++) if (depth[x]) printf(" %d:%ld", x, depth[x]);
  printf("\nrounds by number of bad pieces left:");
  for (int x = 0; x < 16; x++) if (most[x]) printf(" %d:%ld", x, most[x]);
  printf("\n");
  return 0;
}
