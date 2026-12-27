// Do lists of whole blocks halt?  Runs 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- from the tape
//     0 x^n1 M x^n2 M ... x^nk M end        x = 011, M = 01010110110, blank on both sides, head on the first 0, state C
//     end 0: nothing   1: 01   2: 010101101   3: M 1 (101)^4       (the right ends of the real run)
// usage: block_lists STEPS one END n1 n2 ...        one list
//        block_lists STEPS all END K LO HI PART PARTS    every list of K blocks with sizes LO..HI (one share of the work)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 20)
static const char *TM = "1RB0LC1LA0RD0LD1LF0RE0RA1LB1RE0LB---";
static unsigned char t[N];
static int W[12], D[12], S[12], lo = N / 2, hi = N / 2;

static int put(int q, const char *w) { for (; *w; w++) t[q++] = *w == '1'; return q; }

// steps until the halt, counting the halting one; 0 if there is none within `lim` steps
static long run(const int *n, int k, int end, long lim) {
  memset(t + lo - 1, 0, hi - lo + 3);
  int p = N / 2, q = p + 1, s = 2;
  for (int i = 0; i < k; i++) { for (int j = 0; j < n[i]; j++) q = put(q, "011"); q = put(q, "01010110110"); }
  if (end == 1) q = put(q, "01");
  if (end == 2) q = put(q, "010101101");
  if (end == 3) q = put(q, "010101101101101101101101");
  lo = p; hi = q;
  for (long m = 1; m <= lim; m++) {
    int i = 2 * s + t[p];
    if (S[i] < 0) return m;
    t[p] = W[i]; p += D[i]; s = S[i];
    if (p < lo) lo = p;
    if (p > hi) hi = p;
    if (lo < 4 || hi > N - 4) { puts("tape too short"); exit(1); }
  }
  return 0;
}

int main(int c, char **v) {
  for (int i = 0; i < 12; i++) { const char *e = TM + 3 * i; W[i] = e[0] == '1'; D[i] = e[1] == 'R' ? 1 : -1; S[i] = e[2] == '-' ? -1 : e[2] - 'A'; }
  long lim = atol(v[1]);
  int end = atoi(v[3]), n[32], k;
  if (!strcmp(v[2], "one")) {
    for (k = 0; k + 4 < c && k < 32; k++) n[k] = atoi(v[k + 4]);
    long m = run(n, k, end, lim);
    if (m) printf("halts after %ld steps\n", m); else printf("no halt in %ld steps\n", lim);
    return 0;
  }
  k = atoi(v[4]);
  int a = atoi(v[5]), w = atoi(v[6]) - a + 1, part = atoi(v[7]), parts = atoi(v[8]);
  long total = 1, halts = 0, tried = 0;
  for (int i = 0; i < k; i++) total *= w;
  for (long z = part; z < total; z += parts) {
    long y = z;
    for (int i = 0; i < k; i++) { n[i] = a + y % w; y /= w; }
    tried++;
    long m = run(n, k, end, lim);
    if (m) { halts++; printf("halt %ld:", m); for (int i = 0; i < k; i++) printf(" %d", n[i]); puts(""); }
  }
  printf("%ld lists, %ld halt\n", tried, halts);
}
