/* How far does the regular stretch next to an end of the tape ever fall back?
 *
 * For each machine on stdin and each end of the tape: every time the head comes back to within 60 cells of the furthest
 * cell of that end, after having been more than 100 cells away from it, measure for each period P = 1..12 the longest
 * stretch of period P (not all blank) that starts within 60 cells of the head. The setback is the largest drop of that
 * length below its running maximum, counted after step 10^5. A line is printed for the smallest period whose stretch still
 * grows in the last 15/16 of the run (by 30 percent, over at least 300 returns, to more than 300 cells) while the
 * setback stays below 150 cells and below an eighth of the stretch.
 *
 *   gcc -O2 -o setback_screen tools/c/setback_screen.c && ./setback_screen STEPS < machines.txt
 *
 * "a -> b" gives the value after 1/16 of the run and at its end. A measurement, not a proof. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SIZE (1L << 25)
#define PERIODS 12
#define NEAR 60
#define AWAY 100

static unsigned char t[SIZE];

/* longest stretch of period P whose right end is within NEAR cells left of p; cells below lo are blank */
static long stretch(long p, long lo, int P) {
  long best = 0;
  for (int a = 1; a < NEAR; a++) {
    long j = p - a, m = 0;
    int one = 0;
    while (j - m - P > lo && t[j - m] == t[j - m - P]) one |= t[j - m], m++;
    if (one && m > best) best = m;
    if (m > a + NEAR) break; /* longer than the window: a later start only shortens it */
  }
  return best;
}

static void screen(const char *name, int left, long steps) {
  char M[37];
  int k = 0;
  for (const char *q = name; *q && k < 36; q++)
    if (*q != '_') M[k++] = !left ? *q : *q == 'L' ? 'R' : *q == 'R' ? 'L' : *q; /* mirror for the left end */
  if (k < 36) return;
  memset(t, 0, SIZE);
  long p = SIZE / 2, hi = p, lo = p, R = 0, R1 = 0, n;
  long max[PERIODS + 1] = {0}, fall[PERIODS + 1] = {0}, D[PERIODS + 1] = {0}, fall1[PERIODS + 1] = {0},
       D1[PERIODS + 1] = {0};
  int s = 0, far = 0;
  for (n = 0; n < steps; n++) {
    if (n == steps / 16) memcpy(fall1, fall, sizeof fall), memcpy(D1, D, sizeof D), R1 = R;
    const char *e = M + s * 6 + t[p] * 3;
    if (*e == '-') break;
    t[p] = *e - '0';
    p += e[1] == 'R' ? 1 : -1;
    s = e[2] - 'A';
    if (p > hi) hi = p;
    if (p < lo) lo = p;
    if (p < 200 || p > SIZE - 200) break;
    if (p < hi - AWAY) far = 1;
    else if (far && p >= hi - NEAR) {
      far = 0;
      R++;
      for (int P = 1; P <= PERIODS; P++) {
        D[P] = stretch(p, lo, P);
        if (D[P] > max[P]) max[P] = D[P];
        if (n > 100000 && max[P] - D[P] > fall[P]) fall[P] = max[P] - D[P];
      }
    }
  }
  if (n < steps) {
    fprintf(stderr, "%s stopped after %ld steps\n", name, n);
    return;
  }
  for (int P = 1; P <= PERIODS; P++)
    if (R - R1 > 300 && D[P] > 300 && 10 * D[P] > 13 * D1[P] && fall[P] < 150 && fall[P] * 8 < D[P]) {
      printf("%s %c period %d stretch %ld -> %ld setback %ld -> %ld returns %ld -> %ld width %ld\n", name, left ? 'L' : 'R',
             P, D1[P], D[P], fall1[P], fall[P], R1, R, hi - lo);
      fflush(stdout);
      return;
    }
}

int main(int c, char **v) {
  char name[64];
  long steps = c > 1 ? (long)atof(v[1]) : 200000000;
  while (scanf("%63s", name) == 1)
    for (int left = 0; left < 2; left++) screen(name, left, steps);
}
