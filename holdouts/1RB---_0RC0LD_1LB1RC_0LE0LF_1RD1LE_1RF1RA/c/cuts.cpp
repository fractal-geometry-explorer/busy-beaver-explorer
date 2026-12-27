// The block map one cut at a time (the run of lean/CutRun.lean): state (L, m, j, R) is the frame E L (m :: 0 :: j :: R).
//   g++ -O3 -march=native -o cuts cuts.cpp
//   ./cuts run CUTS                 from frame 444 of the machine's own run: total of the blocks, 3 t^2 steps per cut added up
//   ./cuts random N CUTS SEED       random rows of 3 to 7 blocks with total about N, each run for N cuts; counts halts after
//                                   the first 200 cuts of a run
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
typedef long long I;
static I L[4000], R[4000], m, j;  // nearest block last
static int l, r;
static double steps;
enum Res { OK, HALT, OTHER };

static Res cut() {
  if (m < 2) return OTHER;
  I t = (m - 2) / 3, rest = m - 2 - 3 * t, i = l ? L[--l] : 0, x = i + 2 * t + 2;
  steps += 3.0 * t * t;
  if (rest == 0) { m = x; j += t + 1; return OK; }
  if (rest == 1) { R[r++] = j + t; m = x; j = 1; return OK; }
  I a = j + t; x += 5;                               // the sweep to the right end
  if (a == 1) { if (!r) { m = x; j = 1; return OK; } a = R[--r] + 2; }
  else if (a == 2) { m = x; j = r ? R[--r] + 1 : 1; return OK; }
  if (a == 3 && r) return HALT;                      // the pattern of lean/Pair.lean
  for (int k = 0; k < r; k++) if (R[k] < (k ? 2 : 1)) return OTHER;
  L[l++] = x; R[r++] = a - 2;
  while (r > 1) L[l++] = R[--r];
  m = R[--r]; j = 1;
  if (m == 1) m = L[--l] + 5;
  return OK;
}

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "run")) {
    I n = atoll(argv[2]); m = 10; j = 23; R[r++] = 5; R[r++] = 7;
    for (I k = 1; k <= n; k++) {
      Res e = cut();
      if (e != OK) { printf("%s at cut %lld\n", e == HALT ? "HALT" : "case not handled", k); return 0; }
      if (!(k & (k - 1)) || k == n) {
        I sum = m + j; for (int q = 0; q < l; q++) sum += L[q]; for (int q = 0; q < r; q++) sum += R[q];
        printf("%lld cuts: %d blocks, %lld ones, at least %.3g steps\n", k, l + r + 2, sum, steps);
      }
    }
  } else if (argc == 5 && !strcmp(argv[1], "random")) {
    I N = atoll(argv[2]), n = atoll(argv[3]), cuts = 0, runs = 0, halts = 0, other = 0;
    std::mt19937_64 g(atoi(argv[4]));
    while (cuts < n) {
      runs++; l = r = 0; int k = 2 + g() % 5;
      for (int q = 0; q < k; q++) L[l++] = 20 + g() % (2 * N / k);
      m = 20 + g() % (2 * N / k); j = 1;
      for (I s = 0; s < N; s++) { Res e = cut(); if (s >= 200) cuts++; if (e != OK) { if (s >= 200) (e == HALT ? halts : other)++; break; } }
    }
    printf("N = %lld: %lld runs, %lld cuts, %lld halts (%.2g per cut), %lld cases not handled\n", N, runs, cuts, halts, (double)halts / cuts, other);
  }
}
