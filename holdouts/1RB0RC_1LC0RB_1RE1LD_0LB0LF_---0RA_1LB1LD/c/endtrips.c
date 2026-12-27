/* endtrips: the trips to the right end of 1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD, and the clean zone they cross.

   usage: endtrips MAX_STEPS [EVERY]

   Plain simulation from blank tape.  After the first 10^6 steps, every time the head steps from 41 to 40 cells left
   of the rightmost visited cell (hi) it is checked that the state is A and that the last 14 cells are the end word
   T = 01101010101101; such an entry is a trip of lean/EndTrip.lean (`trip`).  The zone length n at the entry is the
   number of copies of 101 between the soup and T: the copies the head has already crossed read 010 and lie left of
   it, and 9 copies lie between it and T.  Printed: a line every EVERY trips (steps, trip, hi, n, 3n/hi), then the
   number of trips, of entries that are not trips (expected 0), the smallest 3n/hi after the first 100 trips, the mean
   and variance of the change of n from one trip to the next, and its histogram.  A halt prints "HALT steps". */
#include <stdio.h>
#include <stdlib.h>

static const int W[6][2] = {{1, 0}, {1, 0}, {1, 1}, {0, 0}, {0, 0}, {1, 1}};
static const int M[6][2] = {{1, 1}, {-1, 1}, {1, -1}, {-1, -1}, {0, 1}, {-1, -1}};
static const int N[6][2] = {{1, 2}, {2, 1}, {4, 3}, {1, 5}, {-1, 0}, {1, 3}};   /* -1: halt (E0) */
static const char *T = "01101010101101";

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: endtrips MAX_STEPS [EVERY]\n"); return 2; }
  long long max = (long long)atof(argv[1]), every = argc > 2 ? atoll(argv[2]) : 1000;
  long long SZ = 1LL << 26;
  unsigned char *t = calloc(SZ, 1);
  long long h = SZ / 2, o = h, hi = h, n = 0, trips = 0, bad = 0, prev = -1, hist[64] = {0};
  double minr = 1e9, sum = 0, sum2 = 0;
  int s = 0;
  while (n < max) {
    int r = t[h];
    if (N[s][r] < 0) { printf("HALT %lld\n", n); return 0; }
    long long ph = h;
    t[h] = W[s][r]; h += M[s][r]; s = N[s][r]; n++;
    if (h > hi) hi = h;
    if (h < 2 || h > SZ - 3) { fprintf(stderr, "tape full\n"); return 4; }
    if (ph == hi - 41 && h == hi - 40 && n > 1000000) {
      int ok = s == 0;
      for (int i = 0; i < 14 && ok; i++) ok = t[hi - 13 + i] == T[i] - '0';
      if (!ok) { bad++; continue; }
      long long q = hi - 41, z = 9;
      while (t[q] == 0 && t[q - 1] == 1 && t[q - 2] == 0) { z++; q -= 3; }
      trips++;
      if (prev >= 0) {
        long long d = z - prev; int k = (int)(d + 32); if (k < 0) k = 0; if (k > 63) k = 63;
        hist[k]++; sum += d; sum2 += (double)d * d;
      }
      prev = z;
      double ratio = 3.0 * z / (hi - o);
      if (trips > 100 && ratio < minr) minr = ratio;
      if (trips % every == 0) printf("%lld trip %lld hi %lld n %lld ratio %.4f\n", n, trips, hi - o, z, ratio);
    }
  }
  long long m = trips - 1;
  printf("steps %lld trips %lld other_entries %lld min_ratio_after_100 %.4f mean_dn %.4f var_dn %.3f\n", n, trips, bad,
         minr, m > 0 ? sum / m : 0, m > 0 ? sum2 / m - (sum / m) * (sum / m) : 0);
  for (int k = 0; k < 64; k++) if (hist[k]) printf("dn %d: %lld\n", k - 32, hist[k]);
  return 0;
}
