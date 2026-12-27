// Every turn of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB from the real endings, in front of every list of pieces
// (27 December 2026).
// The pieces in front of the ending are not fixed in advance: the machine runs from the ending, and whenever the head
// is about to move left of the cells written so far, a new piece is put there, once for every piece (a, k) of the set
//   I0 with a <= AM, k <= KM                                   (EXTRA = 0)
//   the same plus (2, 1)                                        (EXTRA = 1)
//   the same plus (2, 1) and (8, 1)                             (EXTRA = 2)
// so that every list of pieces is covered, of any length.  A branch ends when the head first reaches the last cell of a
// new piece in state D: from there the leftward sweep is the bulk sweep of the rules left_D, enter_block, walk4 and
// edge_* (lean/Rules.lean), which goes on to the left without turning (on pieces with a even and k >= 1).  It counts
// the branches, the halts, and the deepest branch (in pieces), and prints the first halts.
// usage: gcc -O2 -o turnall turnall.c && ./turnall AM KM EXTRA MAXDEPTH < arrivals.txt
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 2000
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static int PA[512], PK[512], NP, MAXD;
static long branches, halts, cut, deep[64], cutd[64];
static int path_a[64], path_k[64];
static int I0(int a, int k) { return a % 2 == 0 && a >= 2 && k >= 1 && k != 2 && k != 4 && (k != 1 || a == 4); }
static int EA, EJ, ES;

// t: tape, p head, s state, lo: leftmost written cell (cells left of lo are not yet chosen), depth: pieces chosen
static void run(unsigned char *t, int p, int s, int lo, int depth, int pend) {
  // pend >= 0: position of the last cell of the newest piece, not yet touched
  for (long z = 0; z < 20000000; z++) {
    if (p == pend) {
      if (s == 3) { branches++; deep[depth]++; return; }   // D on the last cell of an untouched piece: clean
      pend = -1;
    }
    if (p < lo) {                  // a new piece is needed left of lo
      if (depth >= MAXD) { cut++; cutd[depth]++; return; }
      for (int i = 0; i < NP; i++) {
        unsigned char u[N];
        memcpy(u, t, N);
        int len = PA[i] + 2 + 2 * PK[i], q = lo - len;
        if (q < 2) { cut++; return; }
        for (int x = 0; x < PA[i]; x++) u[q + x] = 1;
        for (int x = 0; x < PK[i]; x++) { u[q + PA[i] + 2 + 2 * x] = 1; u[q + PA[i] + 3 + 2 * x] = 0; }
        path_a[depth] = PA[i]; path_k[depth] = PK[i];
        run(u, p, s, q, depth + 1, lo - 2);
      }
      return;
    }
    int r = t[p];
    if (s == 2 && !r) {
      halts++;
      if (halts <= 20) {
        printf("halt: ending %c %d %d, pieces from the end:", 'A' + ES, EA, EJ);
        for (int i = 0; i < depth; i++) printf(" (%d,%d)", path_a[i], path_k[i]);
        printf("\n");
      }
      return;
    }
    t[p] = W[s][r]; p += D[s][r]; s = S[s][r];
    if (p >= N - 2) { cut++; return; }
  }
  cut++;
}

int main(int argc, char **argv) {
  if (argc < 5) return 1;
  int AM = atoi(argv[1]), KM = atoi(argv[2]), extra = atoi(argv[3]);
  MAXD = atoi(argv[4]);
  for (int a = 2; a <= AM; a += 2)
    for (int k = 1; k <= KM; k++)
      if (I0(a, k) || (extra >= 1 && a == 2 && k == 1) || (extra >= 2 && a == 8 && k == 1)) { PA[NP] = a; PK[NP] = k; NP++; }
  static int ea[200], ej[200], es[200];
  int ne = 0;
  char st, line[4096];
  int a, j;
  while (fgets(line, sizeof line, stdin)) {
    if (sscanf(line, " %c %d %d", &st, &a, &j) != 3 || (st != 'B' && st != 'E')) continue;
    int seen = 0;
    for (int e = 0; e < ne; e++) if (ea[e] == a && ej[e] == j && es[e] == st - 'A') seen = 1;
    if (!seen && ne < 200) { ea[ne] = a; ej[ne] = j; es[ne] = st - 'A'; ne++; }
  }
  for (int e = 0; e < ne; e++) {
    static unsigned char t[N];
    memset(t, 0, N);
    EA = ea[e]; EJ = ej[e]; ES = es[e];
    int p = N - 300, lo = p;
    for (int y = 0; y < EA; y++) t[p++] = 1;
    p += 2;
    for (int y = 0; y < EJ; y++) { t[p] = 1; p += 2; }
    t[p++] = 1;
    run(t, p, ES, lo, 0, -1);
  }
  printf("%d endings, %d pieces, depth at most %d: %ld branches ended clean, %ld halts, %ld cut off\n", ne, NP, MAXD,
         branches, halts, cut);
  printf("clean branches by the number of pieces read:");
  for (int i = 0; i < 64; i++) if (deep[i]) printf(" %d:%ld", i, deep[i]);
  printf("\n");
  return 0;
}
