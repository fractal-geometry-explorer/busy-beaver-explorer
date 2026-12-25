// The right end of the tape of 1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD, seen at every arrival: the head comes from more than 100 cells away and is 60
// cells from the right end for the first time. D is the number of cells of the stretch (001)^* that ends at the head.
//   - how much D changes from one arrival to the next, even and odd arrivals apart, after 200 arrivals;
//   - every new largest fall of D below its maximum so far;
//   - with a third argument n: at every n-th arrival the whole tape is counted, and
//       cells from the first to the last 1  =  WIDTH + 5 R + 3 L,      n(11) + 2 n(1001) + 2 n(10101)  =  ENERGY + 4 R + L
//     are tested, where R is the number of arrivals, L the number of visits that gave a new leftmost cell, and n(w) the number of places where w is
//     on the tape. The two constants are read off at the 200th arrival.
//     gcc -O2 -o right_end right_end.c && ./right_end STEPS [n]        (3e9 steps: 20 seconds)
#include <stdio.h>
#include <stdlib.h>

#define SIZE (1L << 25)
static unsigned char t[SIZE];
static long hist[2][2000];

static void count(long lo, long hi, long *width, long *energy) {
  long first = 0, last = 0;
  unsigned x = 0;
  *energy = 0;
  for (long i = lo - 4; i <= hi; i++) {
    if (t[i]) last = i, first = first ? first : i;
    x = (x << 1 | t[i]) & 31;
    *energy += ((x & 3) == 3) + 2 * ((x & 15) == 9) + 2 * (x == 21);
  }
  *width = last - first + 1;
}

int main(int argc, char **argv) {
  const char *table = "1RB0RC1LC0RB1RE1LD0LB0LF---0RA1LB1LD";
  long steps = atof(argv[1]), every = argc > 2 ? atol(argv[2]) : 0;
  long p = SIZE / 2, hi = p, lo = p, R = 0, L = 0, before = 0, most = 0, fall = 0, width0 = 0, energy0 = 0, tests = 0, wrong = 0;
  int s = 0, far = 0, farLeft = 0;
  for (long n = 0; n < steps; n++) {
    const char *e = table + s * 6 + t[p] * 3;
    if (*e == '-') return printf("halt at step %ld\n", n), 0;
    t[p] = *e - '0';
    p += e[1] == 'R' ? 1 : -1;
    s = e[2] - 'A';
    if (p > hi) hi = p;
    if (p < lo) {
      lo = p;
      if (farLeft) L++, farLeft = 0;
    }
    if (p < 100 || p > SIZE - 100) return puts("tape too short"), 1;
    if (p > lo + 100) farLeft = 1;
    if (p < hi - 100) far = 1;
    else if (far && p == hi - 60) {
      long D = 0, width, energy;
      while (t[p - 1 - D] == t[p - 4 - D]) D++;
      far = 0, R++;
      if (R > 200) {
        hist[R & 1][D - before + 1000]++;
        if (D > most) most = D;
        if (most - D > fall) fall = most - D, printf("fall of %ld at arrival %ld, step %ld, D = %ld\n", fall, R, n, D), fflush(stdout);
      }
      before = D;
      if (every && (R == 200 || (R > 200 && R % every == 0))) {
        count(lo, hi, &width, &energy);
        if (R == 200) width0 = width - 5 * R - 3 * L, energy0 = energy - 4 * R - L, printf("WIDTH %ld ENERGY %ld\n", width0, energy0);
        tests++, wrong += width != width0 + 5 * R + 3 * L || energy != energy0 + 4 * R + L;
      }
    }
  }
  for (int o = 0; o < 2; o++) {
    printf(o ? "odd arrivals: " : "even arrivals: ");
    for (int i = 0; i < 2000; i++)
      if (hist[o][i]) printf(" %d (%ld)", i - 1000, hist[o][i]);
    puts("");
  }
  printf("%ld arrivals, %ld visits left, D = %ld, right end %ld; laws tested %ld times, wrong %ld times\n", R, L, before, hi - SIZE / 2, tests, wrong);
}
