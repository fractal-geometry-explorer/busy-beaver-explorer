// One round of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB from an ending and the pieces in front of it (27 December 2026).
// Reads states "S a j a1 k1 ... aM kM": the ending 1^a 00 (10)^j 1 in state S (head on the blank to its right) and the
// last M pieces before it.  For each of V fixed random fillers of F pieces in I0 (a even 2 to 20, k 1 to 12, seed 11)
// put in front, it runs one round (to the next new cell on the right after a new cell on the left) and prints
// "state -> next state", the next state being the new ending and the M pieces before it, or HALT, ODD, UNDECIDED.
// With V = -L instead: 10 fixed pieces in I0, then every list of L pieces of I0 with a <= 12, k <= 7 (F ignored).
// Used by py/endclose.py.  usage: gcc -O2 -o endclose endclose.c && ./endclose M V F < states
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 40000
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static unsigned char t[N];
static int I0(int a, int k) { return a % 2 == 0 && a >= 2 && k >= 1 && k != 2 && k != 4 && (k != 1 || a == 4); }
static int put(int p, int a, int k) { for (int x = 0; x < a; x++) t[p++] = 1; p += 2; for (int x = 0; x < k; x++) { t[p] = 1; p += 2; } return p; }
int main(int argc, char **argv) {
  int M = atoi(argv[1]), V = atoi(argv[2]), F = atoi(argv[3]);
  static int (*FA)[64], (*FK)[64];
  if (V > 0) {
    FA = malloc(sizeof(int[64]) * V); FK = malloc(sizeof(int[64]) * V);
    srand(11);
    for (int v = 0; v < V; v++) for (int i = 0; i < F; i++) { int a, k; do { a = 2 * (1 + rand() % 10); k = 1 + rand() % 12; } while (!I0(a, k)); FA[v][i] = a; FK[v][i] = k; }
  } else {  // V = -L: 10 fixed pieces, then every list of L pieces of I0 with a <= 12, k <= 7
    static const int fixed[10][2] = {{8, 3}, {6, 5}, {4, 1}, {12, 7}, {4, 3}, {10, 5}, {4, 1}, {8, 6}, {6, 3}, {16, 9}};
    int L = -V, PA[64], PK[64], np = 0;
    for (int a = 2; a <= 12; a += 2) for (int k = 1; k <= 7; k++) if (I0(a, k)) { PA[np] = a; PK[np] = k; np++; }
    V = 1; for (int i = 0; i < L; i++) V *= np;
    F = 10 + L;
    FA = malloc(sizeof(int[64]) * V); FK = malloc(sizeof(int[64]) * V);
    for (int v = 0; v < V; v++) {
      for (int i = 0; i < 10; i++) { FA[v][i] = fixed[i][0]; FK[v][i] = fixed[i][1]; }
      for (int i = 0, x = v; i < L; i++, x /= np) { FA[v][10 + L - 1 - i] = PA[x % np]; FK[v][10 + L - 1 - i] = PK[x % np]; }
    }
  }
  char st; int ea, ej, pa[32], pk[32];
  while (scanf(" %c %d %d", &st, &ea, &ej) == 3) {
    for (int i = 0; i < M; i++) if (scanf("%d %d", &pa[i], &pk[i]) != 2) return 1;
    for (int v = 0; v < V; v++) {
      memset(t, 0, N);
      int p = N / 2 - 3000, lo = p;
      for (int i = 0; i < F; i++) p = put(p, FA[v][i], FK[v][i]);
      for (int i = 0; i < M; i++) p = put(p, pa[i], pk[i]);
      for (int y = 0; y < ea; y++) t[p++] = 1;
      p += 2; for (int y = 0; y < ej; y++) { t[p] = 1; p += 2; }
      t[p++] = 1;
      int s = st == 'E' ? 4 : 1, hi = p, left = 0, done = 0;
      for (long z = 0; z < 100000000; z++) {
        int r = t[p];
        if (s == 2 && !r) { done = 2; break; }
        t[p] = W[s][r]; p += D[s][r]; s = S[s][r];
        if (p < lo) { lo = p; left = 1; } else if (p > hi) { hi = p; if (left) { done = 1; break; } }
      }
      printf("%c %d %d", st, ea, ej); for (int i = 0; i < M; i++) printf(" %d %d", pa[i], pk[i]);
      if (done != 1) { printf(" -> %s\n", done == 2 ? "HALT" : "UNDECIDED"); continue; }
      int q = hi - 2, jj = 0, aa = 0, ok = t[hi - 1] == 1 && t[hi] == 0;
      while (ok && t[q] == 0 && t[q - 1] == 1) { jj++; q -= 2; }
      if (ok && t[q] == 0 && t[q - 1] == 0) { q -= 2; while (t[q] == 1) { aa++; q--; } } else ok = 0;
      if (!ok || (s != 1 && s != 4)) { printf(" -> ODD\n"); continue; }
      // the M pieces before the ending: parse from the left and keep the last M complete pieces before q+1
      int i = lo, n = 0, A[4000], K[4000];
      while (t[i] == 0) i++;
      while (i <= q && n < 4000) { int a = 0, k = 0; while (t[i] == 1) { a++; i++; } if (t[i] || t[i + 1]) break; i += 2;
        while (t[i] == 1 && t[i + 1] == 0 && i + 1 <= q) { k++; i += 2; } A[n] = a; K[n] = k; n++; }
      printf(" -> %c %d %d", s == 4 ? 'E' : 'B', aa, jj);
      for (int u = n - M; u < n; u++) printf(" %d %d", A[u], K[u]);
      printf("\n");
    }
  }
  return 0;
}
