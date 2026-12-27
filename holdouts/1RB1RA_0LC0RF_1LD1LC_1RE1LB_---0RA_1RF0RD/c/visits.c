/* The word W of 1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD at every visit, as changes of the counts of its K-cell pieces.
 *
 * usage: visits K VISITS     (binary int32 on stdout, summary on stderr)
 *
 * The run of ones right of W is taken as endless; a visit ends when A is at its foot, and C then comes back in at the
 * last cell of W.  The first visit starts, as from blank tape, with an empty W.  For each visit: the number m of
 * pieces whose count changed, then m pairs (piece, change).  Bit 0 of a piece is its rightmost cell. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { A, B, C, D, E, F };
static const int WR[6][2] = {{1, 1}, {0, 0}, {1, 1}, {1, 1}, {-1, 0}, {1, 0}};
static const int MV[6][2] = {{1, 1}, {-1, 1}, {-1, -1}, {1, -1}, {0, 1}, {1, 1}};
static const int NX[6][2] = {{B, A}, {C, F}, {D, C}, {E, B}, {A, A}, {F, D}};

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  int K = atoi(argv[1]);
  long V = atol(argv[2]), size = 1L << 26, base = size / 2;
  uint8_t *t = calloc(size, 1), *old = calloc(size, 1), *mark = calloc(1 << K, 1);
  int32_t *cnt = calloc(1 << K, 4);
  int *changed = malloc(sizeof(int) << 22);
  long p = base, h = base - 1, ones = base; /* W is t[..p-1]; cells from `ones` on are ones not yet written out */
  int q = C;
  for (long v = 0; v < V; v++) {
    long p0 = p, low = h;
    for (;;) {
      if (h >= ones) t[ones++] = 1;
      if (q == A && h >= p) break;
      int a = t[h];
      if (q == E && !a) { fprintf(stderr, "halt at visit %ld\n", v); return 0; }
      t[h] = WR[q][a];
      if (h >= p) p = h + 1;
      if (h < low) low = h;
      h += MV[q][a];
      q = NX[q][a];
    }
    while (p > base - 64 && t[p - 1]) p--; /* ones next to the run join it */
    long from = p < low ? p : low;
    int nt = 0, m = 0;
    for (long i = from; i < p0 || i < p; i++) {
      if (i < p0) {
        int x = 0;
        for (int j = K - 1; j >= 0; j--) x = x * 2 + old[i - j];
        changed[nt++] = x; cnt[x]--;
      }
      if (i < p) {
        int x = 0;
        for (int j = K - 1; j >= 0; j--) x = x * 2 + t[i - j];
        changed[nt++] = x; cnt[x]++;
      }
    }
    for (int i = 0; i < nt; i++) {
      int x = changed[i];
      if (cnt[x] && !mark[x]) { mark[x] = 1; changed[m++] = x; }
    }
    int32_t mm = m;
    fwrite(&mm, 4, 1, stdout);
    for (int i = 0; i < m; i++) {
      int32_t o[2] = {changed[i], cnt[changed[i]]};
      fwrite(o, 4, 2, stdout);
      cnt[changed[i]] = 0; mark[changed[i]] = 0;
    }
    for (long i = from; i < p || i < p0; i++) old[i] = i < p ? t[i] : 1;
    h = p - 1; q = C;
  }
  fprintf(stderr, "%ld visits, W %ld cells right of the start\n", V, p - base);
  return 0;
}
