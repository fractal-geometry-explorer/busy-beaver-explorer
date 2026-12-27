/* steps.c: the exact number of machine steps of R rounds of the halving cascade of
   1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---, from the list [1, 1] (step 13 of the run from blank tape),
   with the step counts of lean/Cost.lean (roundC): the number that lean/Long.lean proves with native_decide.

   usage: gcc -O2 -o steps c/steps.c && ./steps 2000000000      (about 40 s; prints 13 + the sum of the round costs) */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
#define CAP (1 << 20)
static u64 a[CAP];
static long lo, hi;
static u64 swC(u64 h) { return h == 1 ? 3 : h + 2; }                 /* one move of the sweep back */
static u128 roundsC(u128 r, u128 e) { return 2 * r * r + 2 * e * r + 9 * r; }
static void put(long j) { while (hi <= j) a[hi++] = 0; }             /* a block 0 past the end of the list */
int main(int argc, char **argv) {
  long R = argc > 1 ? atol(argv[1]) : 2000000000;
  lo = CAP / 2; hi = lo; a[hi++] = 1; a[hi++] = 1;
  u128 total = 13;
  for (long i = 0; i < R; i++) {
    if (hi >= CAP - 64) { long L = hi - lo; for (long q = 0; q < L; q++) a[CAP / 2 + q] = a[lo + q]; lo = CAP / 2; hi = lo + L; }
    put(lo + 2);
    if (a[lo] == 1) {                                                /* the merge: 2x + 21 steps */
      u64 x = a[lo + 1];
      total += 2 * (u128)x + 21;
      a[lo + 2] += 1; a[lo + 1] = x + 3; lo++;
      continue;
    }
    u64 u = a[lo] - 2; long j = lo; u128 c = 4, sw = 0;
    for (;;) {
      c += u + roundsC(u / 2, u % 2);
      put(j + 2);
      u64 n = a[j + 1];
      if (u & 1) {                                                   /* odd: to the gap, sweep back to the wall */
        u64 k = u / 2, N = n + k;
        a[j] = k + 1; a[j + 1] = N + 4; a[j + 2] += 1;
        c += (u128)(N + 20) + (N + 2 + 5) + swC(k + 1) + sw + 2;
        break;
      }
      if (n + u / 2 == 0) { printf("halt in round %ld\n", i + 1); return 1; }
      c += 7; a[j] = u / 2 + 1; sw += swC(u / 2 + 1); u = n + u / 2 - 1; j++;   /* even: on into the next block */
    }
    total += c;
  }
  char buf[64]; int p = 63; buf[p] = 0; u128 x = total;
  do { buf[--p] = '0' + (int)(x % 10); x /= 10; } while (x);
  printf("%ld rounds: %s steps\n", R, buf + p);
  return 0;
}
