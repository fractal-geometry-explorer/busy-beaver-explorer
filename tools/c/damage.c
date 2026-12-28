/* damage MACHINE N SEED LO HI
 *
 * N damaged tapes for tools/lean/stream/many.sh.  The run from blank tape is stopped at N random steps between LO and HI; each time one to
 * three random cells of the visited part are flipped in a copy of the tape, and the copy is printed as a line "cells STATE cells", with
 * the head on the first cell after the letter.   gcc -O2 -o damage tools/c/damage.c
 */
#include <stdio.h>
#include <stdlib.h>

static char t[4000000];
static unsigned long long rs = 88172645463325252ULL;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static int cmp(const void *a, const void *b) { long x = *(long *)a, y = *(long *)b; return (x > y) - (x < y); }

int main(int c, char **v) {
  if (c < 6) { fprintf(stderr, "damage MACHINE N SEED LO HI\n"); return 1; }
  const char *m = v[1];
  int N = atoi(v[2]), s = 0;
  long lo = atof(v[4]), hi = atof(v[5]), *at = malloc(N * sizeof *at), p = sizeof t / 2, l = p, r = p, n = 0;
  rs ^= atol(v[3]) * 2654435761u;
  for (int i = 0; i < 20; i++) rnd();
  for (int i = 0; i < N; i++) at[i] = lo + rnd() % (hi - lo);
  qsort(at, N, sizeof *at, cmp);
  for (int i = 0; i < N; i++) {
    for (; n < at[i]; n++) {
      const char *e = m + s * 7 + t[p] * 3;
      if (*e == '-') return 1;
      t[p] = *e - '0'; p += e[1] == 'R' ? 1 : -1; s = e[2] - 'A';
      if (p < l) l = p;
      if (p > r) r = p;
      if (p < 2 || p > (long)sizeof t - 3) return 1;
    }
    int k = 1 + rnd() % 3;
    long f[3];
    for (int j = 0; j < k; j++) { f[j] = l + rnd() % (r - l + 1); t[f[j]] ^= 1; }
    for (long x = l; x <= r; x++) { if (x == p) putchar('A' + s); putchar('0' + t[x]); }
    putchar('\n');
    while (k-- > 0) t[f[k]] ^= 1;
  }
}
