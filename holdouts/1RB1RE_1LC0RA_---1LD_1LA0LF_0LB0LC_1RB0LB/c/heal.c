// How the bulk of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB repairs one bad piece (27 December 2026).
// A tape in the completed-rightward-sweep format, P1 ... P100 1 00 1, with 99 random pieces in I0 (a even 2 to 20, k 1 to
// 10) and one given piece at place 50; the machine runs round after round (a round ends at the first new cell on the
// right after a new cell on the left).  After each round the pieces are read again; the bad piece is repaired in the
// first round after which no piece outside I0 is left more than 25 places from the right end (the first 3 are skipped).
// Prints, for each bad piece, the number of tapes repaired after 1, 2, 3, ... rounds, and halts.
// usage: gcc -O2 -o heal heal.c && ./heal 200        (about 20 s)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 400000
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static unsigned char t[N];
static int A[20000], K[20000];
static int I0(int a, int k) { return a % 2 == 0 && a >= 2 && k >= 1 && k != 2 && k != 4 && (k != 1 || a == 4); }
static int put(int p, int a, int k) {
  for (int x = 0; x < a; x++) t[p++] = 1;
  p += 2;
  for (int x = 0; x < k; x++) { t[p] = 1; p += 2; }
  return p;
}
static int parse(int lo, int hi) {
  int i = lo, n = 0;
  while (i < hi && t[i] == 0) i++;
  while (i < hi - 4 && n < 20000) {
    int a = 0, k = 0;
    while (t[i] == 1) { a++; i++; }
    if (t[i] || t[i + 1]) break;
    i += 2;
    while (i + 1 < hi && t[i] == 1 && t[i + 1] == 0) { k++; i += 2; }
    A[n] = a; K[n] = k; n++;
  }
  return n;
}
int main(int argc, char **argv) {
  int trials = argc > 1 ? atoi(argv[1]) : 200;
  static const int bad[][2] = {{2, 1}, {6, 1}, {8, 1}, {10, 1}, {12, 1}, {2, 2}, {4, 2}, {6, 2}, {8, 2}, {10, 2},
                               {12, 2}, {16, 2}, {2, 4}, {4, 4}, {6, 4}, {8, 4}, {12, 4}, {14, 4}};
  const int NP = 100, BI = 50, R = 12;
  for (unsigned b = 0; b < sizeof bad / sizeof bad[0]; b++) {
    int heal[R + 1], halts = 0, unrepaired = 0;
    memset(heal, 0, sizeof heal);
    srand(7);
    for (int tr = 0; tr < trials; tr++) {
      memset(t, 0, N);
      int p = N / 2 - 20000, lo = p, hi;
      for (int i = 0; i < NP; i++) {
        int a, k;
        if (i == BI) { a = bad[b][0]; k = bad[b][1]; }
        else do { a = 2 * (1 + rand() % 10); k = 1 + rand() % 10; } while (!I0(a, k));
        p = put(p, a, k);
      }
      t[p] = 1; p += 3; t[p] = 1; p++;
      hi = p;
      int s = 1, left = 0, round = 0, healed = -1;  // the head is in state B on the last 1
      long long z = 0;
      while (round < R && z < 2000000000LL) {
        int r = t[p];
        if (s == 2 && r == 0) { halts++; break; }
        t[p] = W[s][r]; p += D[s][r]; s = S[s][r]; z++;
        if (p < lo) { lo = p; left = 1; }
        else if (p > hi) {
          hi = p;
          if (left) {
            left = 0; round++;
            int n = parse(lo, hi), nb = 0;
            for (int i = 3; i < n - 25; i++) if (!I0(A[i], K[i])) nb++;
            if (!nb) { healed = round; break; }
          }
        }
      }
      if (healed >= 0) heal[healed]++;
      else if (round >= R) unrepaired++;
    }
    printf("(%d, %d): halts %d, not repaired in %d rounds %d; repaired after", bad[b][0], bad[b][1], halts, R, unrepaired);
    for (int i = 1; i <= R; i++) if (heal[i]) printf(" %d:%d", i, heal[i]);
    printf("\n");
  }
  return 0;
}
