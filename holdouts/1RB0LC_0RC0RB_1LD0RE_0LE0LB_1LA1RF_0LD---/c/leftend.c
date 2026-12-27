/* The detour table 1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD--- step by step: prints the block list b1 b2 ... of
   0^inf A> 0 (10)^b1 1 (10)^b2 1 ... 0^inf at every left-end event (A on a 0 after a move left, only zeros to its
   left).  Compared with the exact map by py/detour.py check.
   cc -O2 -o leftend leftend.c;  ./leftend START_STATE STEPS */
#include <stdio.h>
#include <stdlib.h>
static unsigned char t[1 << 26];
int main(int c, char **v) {
  static const int W[6][2] = {{1, 0}, {0, 0}, {1, 0}, {0, 0}, {1, 1}, {0, 9}};
  static const int D[6][2] = {{1, -1}, {1, 1}, {-1, 1}, {-1, -1}, {-1, 1}, {-1, 0}};
  static const int N[6][2] = {{1, 2}, {2, 1}, {3, 4}, {4, 1}, {0, 5}, {3, -1}};
  long n = 1 << 25, p = n, lo = n, hi = n, steps = (long)atof(v[2]);
  int q = v[1][0] - 'A', last = 0;
  (void)c;
  for (long s = 0; s < steps; s++) {
    int y = t[p];
    if (!q && !y && last < 0 && p <= lo) {
      while (hi > p && !t[hi]) hi--;
      long i = p + 1;
      int ok = i <= hi;
      for (long j = i; ok && j <= hi;) {           /* the same parse without printing first */
        while (j + 1 <= hi && t[j] && !t[j + 1]) j += 2;
        if (!t[j]) ok = 0;
        j++;
      }
      if (ok) {
        while (i <= hi) {
          long b = 0;
          while (i + 1 <= hi && t[i] && !t[i + 1]) i += 2, b++;
          printf("%ld ", b);
          i++;
        }
        puts("");
      }
    }
    if (N[q][y] < 0) { printf("halt %ld\n", s + 1); return 0; }
    t[p] = W[q][y]; last = D[q][y]; p += last; q = N[q][y];
    if (p > hi) hi = p;
    if (p < lo) lo = p;
    while (lo < p && !t[lo]) lo++;
  }
  return 0;
}
