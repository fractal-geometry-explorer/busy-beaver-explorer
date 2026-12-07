// Item 49 of leads-50-20261207 (7 December 2026): do the runs of 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- and of
// its mirror twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- (this table started in state E) ever share a
// configuration?  If they did, every later configuration would be shared too.
//
// usage: orbitmeet START STEPS     START 0 = A (this machine from blank tape), 4 = E (the mirror twin)
//
// Event (a function of the configuration only, so a shared configuration gives shared events from then on): the head
// is in state C and every cell at or left of it is 0.  For each event one line:
//   step  length (head to last 1)  hash of that word  hash of its last 3000 cells
// FNV-1a 64-bit hashes.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static const int W[6][2] = {{1,0},{1,0},{1,0},{1,0},{1,0},{1,-1}};
static const int Dd[6][2] = {{1,1},{1,-1},{-1,-1},{1,1},{-1,1},{1,0}};
static const int N[6][2] = {{1,5},{2,4},{3,2},{4,3},{1,0},{2,-1}};
#define SZ (1L << 27)
static uint64_t fnv(const unsigned char *t, long a, long b) {
  uint64_t h = 1469598103934665603ULL;
  for (long k = a; k <= b; k++) { h ^= t[k]; h *= 1099511628211ULL; }
  return h;
}
int main(int argc, char **argv) {
  int s = atoi(argv[1]); long long maxs = atoll(argv[2]);
  unsigned char *t = calloc(SZ, 1); long p = SZ / 2, hi = p, lo1 = SZ - 10; t[SZ - 10] = 1;  // sentinel 1
  for (long long i = 0; i < maxs; i++) {
    int c = t[p]; int ns = N[s][c];
    if (ns < 0) { printf("HALT %lld\n", i); return 0; }
    int w = W[s][c]; t[p] = w;
    if (w && p < lo1) lo1 = p; else if (!w && p == lo1) { while (!t[lo1]) lo1++; }
    p += Dd[s][c]; s = ns; if (p > hi) hi = p;
    if (s == 2 && p < lo1) {
      long b = hi; while (b > p && t[b] == 0) b--;
      long a3 = b - 2999 > p ? b - 2999 : p;
      printf("%lld %ld %016llx %016llx\n", i + 1, b - p + 1, (unsigned long long)fnv(t, p, b),
             (unsigned long long)fnv(t, a3, b));
    }
    if (p < 2 || p > SZ - 20) { fprintf(stderr, "tape\n"); return 1; }
  }
  return 0;
}
