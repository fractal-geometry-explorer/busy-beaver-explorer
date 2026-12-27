// Every turn at the right end of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB from the endings that the run makes, in front
// of every short list of small pieces (27 December 2026).
// The endings are the distinct (state, a, j) of arrivals.txt (c/arrivals.c): the tape ends 1^a 00 (10)^j 1 and the head
// is on the blank right of the last 1 in that state.  In front of the ending go L pieces, every list of them from the set
//   I0 with a <= AM, k <= KM, plus (2, 1)          (EXTRA = 0)
//   the same plus (8, 1)                           (EXTRA = 1)
// and in front of those six stoppers (8, 3).  The machine runs until the head is left of the second stopper (the turn is
// over and the leftward sweep goes on), or it halts.  Also counted: turns that went into the stoppers and came
// back out of them (more than 30 cells in, then right of them again: the turn reached further than the L pieces).
// usage: gcc -O2 -o turnex turnex.c && ./turnex L AM KM EXTRA < arrivals.txt
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 20000
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static unsigned char t[N];
static int EA[200], EJ[200], ES[200], NE;
static int PA[256], PK[256], NP;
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
      if (I0(x, k) || (k == 1 && x == 2) || (extra && k == 1 && x == 8)) { PA[NP] = x; PK[NP] = k; NP++; }
  long turns = 0, halts = 0, deep = 0, undecided = 0;
  for (int e = 0; e < NE; e++) {
    int idx[16] = {0};
    for (;;) {
      memset(t, 0, N);
      int p = 100, bound = 0, guard_end;
      for (int g = 0; g < 6; g++) { if (g == 2) bound = p; p = put(p, 8, 3); }
      guard_end = p;
      for (int q = 0; q < L; q++) p = put(p, PA[idx[q]], PK[idx[q]]);
      for (int y = 0; y < EA[e]; y++) t[p++] = 1;
      p += 2;
      for (int y = 0; y < EJ[e]; y++) { t[p] = 1; p += 2; }
      t[p++] = 1;
      int s = ES[e], entered = 0, back = 0, done = 0;
      turns++;
      for (long z = 0; z < 50000000; z++) {
        int r = t[p];
        if (s == 2 && !r) {
          halts++; done = 1;
          if (halts <= 30) {
            printf("halt: ending %c %d %d, pieces", 'A' + ES[e], EA[e], EJ[e]);
            for (int q = 0; q < L; q++) printf(" (%d,%d)", PA[idx[q]], PK[idx[q]]);
            printf("\n");
          }
          break;
        }
        t[p] = W[s][r]; p += D[s][r]; s = S[s][r];
        if (p < guard_end - 30) entered = 1;
        else if (entered && p >= guard_end) back = 1;
        if (p < bound) { done = 1; break; }
      }
      if (!done) undecided++;
      if (back) deep++;
      int q = L - 1;
      while (q >= 0 && ++idx[q] == NP) idx[q--] = 0;
      if (q < 0) break;
    }
  }
  printf("%d endings, %d pieces, lists of %d: %ld turns, %ld halts, %ld undecided; %ld turns came back out of the stoppers\n", NE,
         NP, L, turns, halts, undecided, deep);
  return 0;
}
