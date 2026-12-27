// The digit map of 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA (proved in lean/Digits.lean), run from the word at step 29,520.
//   g++ -O3 -march=native -o digits digits.cpp && ./digits 6000000000        (about 70 s; the left record is at 4,946,862,998)
// The digits 2 at the right end never change except that their number grows, so they are only counted: every excursion
// adds 2 cells, which gives their number back when it is needed.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
typedef long long ll;
static const int CAP = 1 << 22;
static int d[CAP], t[CAP];
int main(int argc, char **argv) {
  ll N = argc > 1 ? atoll(argv[1]) : 6000000000LL;
  int n = 0, a = 4;
  for (int x : {0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1}) d[n++] = x;
  for (int k = 0; k < 24; k++) d[n++] = 0, d[n++] = 1;
  for (int x : {0, 2, 1, 0}) d[n++] = x;
  ll W = a;  // cells of the word: a + sum of 2 d + 2
  for (int i = 0; i < n; i++) W += 2 * d[i] + 2;
  int front = n;
  for (ll e = 0; e < N; e++) {
    while (n && d[n - 1] == 2) n--;
    int i = n - 1;
    while (i >= 0 && d[i]) i--;
    if (i < 0) {
      if (a == 1) { printf("HALT in excursion %lld\n", e + 1); return 0; }
      ll s = W - a;
      for (int j = 0; j < n; j++) s -= 2 * d[j] + 2;
      printf("left record after %lld excursions: leftmost block %d, digits ", e, a);
      for (int j = 0; j < n; j++) printf("%d ", d[j]);
      printf("and %lld digits 2 (remainder %lld), %lld cells\n", s / 6, s % 6, W);
      return 0;
    }
    int o = 0, c = 1, pos;
    for (int j = i + 1; j < n; j++) {
      int b = d[j];
      if (b == 1) { c += 2; continue; }
      t[o++] = c;
      for (int q = 2; q < b; q++) t[o++] = 0;
      c = 2;
    }
    t[o++] = c;
    if (i >= 1 && d[i - 1]) d[i - 1]--, pos = i + 1;
    else if (i >= 2) d[i - 2]++, pos = i - 1;
    else {
      if (i == 1) a += 2, pos = 0;
      else if (a >= 3) a -= 2, pos = 1;
      else a = 3 - a, pos = 0;
      printf("excursion %lld: leftmost block now %d\n", e + 1, a);
    }
    if (pos + o + 8 > CAP) { puts("word too long"); return 1; }
    memcpy(d + pos, t, o * sizeof(int));
    n = pos + o;
    W += 2;
    if (pos < front) { front = pos; printf("first %d digits left, excursion %lld\n", front, e + 1); fflush(stdout); }
  }
  printf("no halt in %lld excursions\n", N);
}
