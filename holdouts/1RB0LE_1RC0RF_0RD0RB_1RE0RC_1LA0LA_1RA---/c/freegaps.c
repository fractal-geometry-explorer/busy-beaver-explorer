// Cycles of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- on the word P left of the last gap K, with random gap remainders.
// After each cycle every large gap inside P (BIG or more zeros) gets a new random odd length just above BIG, and K a
// length of 2|P| + 160 or a little more with the remainder mod 4 that the cycle left.  Counts halts, and the
// different words before the first large gap ("first clusters") and between large gaps ("later clusters").
// usage: freegaps SEED SECONDS BIG KEEP     KEEP: number of large gaps kept
//        W=1 prints each new first cluster to stderr; EVERY=n prints P every n cycles as "P <word>"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define N (1 << 20)
#define ST "1100011100000111011100011101110111011100011100000001110111"
static unsigned char t[N];
#define HS (1 << 24)
static unsigned long ht[HS];
static long dist[2], nx = 1000;
static int mxc;
static char P[N], Z[N];
int main(int c, char** v) {
  const char* T = "1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---";
  srand48(atoi(v[1]));
  double sec = atof(v[2]);
  long ev = getenv("EVERY") ? atol(getenv("EVERY")) : 0;
  int BIG = atoi(v[3]), KEEP = atoi(v[4]);
  long O = N / 4, cyc = 0, halts = 0, maxL = 0, len = 0, odd = 0;
  strcpy(P, ST);
  int r = 1;
  while ((double)clock() / CLOCKS_PER_SEC < sec) {
    int L = strlen(P);
    if (L > maxL) maxL = L;
    len += L;
    long K = 4 * (L / 2 + 40) + r, lo = O, hi, p = O + L + K, s = 0;
    for (int i = 0; i < L; i++) t[O + i] = P[i] - 48;
    t[p++] = 1;
    hi = p;
    int q = 4, ok = 0;
    long r1 = 0, z = 0;
    for (; s < 200000000; s++) {
      if (q == 4 && !t[p] && p == hi && t[p - 1] && s) {
        z = 0;
        long g = p - 2;
        while (!t[g] && g > lo) {
          g--;
          z++;
        }
        if (z > K / 2 + 4 && t[g] && t[g - 1] && t[g - 2]) {
          r1 = g;
          ok = 1;
          break;
        }
      }
      if (q == 4 && !t[p] && p == hi && t[p - 1]) {
        long g = p - 2, m = 0;
        while (!t[g] && t[g - 1]) {
          m++;
          g -= 2;
        }
        if (m >= 2 && t[g] && t[g - 1] && !t[g - 2] && t[g - 3]) {
          m--;
          g += 2;
          long zz = 0, x = g - 6;
          while (x > lo && !t[x]) {
            zz++;
            x--;
          }
          if (zz >= 12) {
            long k = (zz - 8) / 4, nz = zz - 4 * k, nm = m + 4 * k;
            x = g - 5 - zz + nz;
            t[x] = 1;
            t[x + 1] = 0;
            t[x + 2] = t[x + 3] = t[x + 4] = 1;
            t[x + 5] = 0;
            x += 6;
            for (long i = 0; i < nm; i++) {
              t[x++] = 1;
              t[x++] = 0;
            }
            t[x++] = 1;
            p = hi = x;
            s += k * (4 * m + 40) + 8 * k * (k - 1);
            continue;
          }
        }
      }
      const char* a = T + 6 * q + 3 * t[p];
      if (a[0] == '-') {
        halts++;
        printf("HALT after %ld cycles: P %s K %ld\n", cyc, P, K);
        fflush(stdout);
        break;
      }
      t[p] = a[0] - '0';
      p += a[1] == 'R' ? 1 : -1;
      q = a[2] - 'A';
      if (p < lo) lo = p;
      if (p > hi) hi = p;
    }
    if (!ok) {
      if (s >= 200000000) printf("NO CYCLE after %ld: P %s K %ld\n", cyc, P, K);
      strcpy(P, ST);
      r = 1;
      memset(t + lo, 0, hi - lo + 2);
      cyc++;
      continue;
    }
    // read P', shorten the large gaps
    int n = 0, big = 0;
    for (long i = lo; i <= r1;) {
      if (t[i]) {
        P[n++] = '1';
        i++;
        continue;
      }
      long j = i;
      while (!t[j]) j++;
      long g = j - i;
      if (g % 2 == 0) odd++;
      if (g >= BIG) {
        if (++big > KEEP) {
          P[n++] = 0;
          n--;
          break;
        }
        g = BIG + (BIG % 2 == 0) + 2 * (lrand48() % 8);
      }
      for (long k = 0; k < g; k++) P[n++] = '0';
      i = j;
    }

    P[n] = 0;
    r = z % 4;
    {
      char* b = P;
      int idx = 0;
      while (1) {
        char* e = b;
        int zc = 0;
        while (*e && zc < BIG) {
          if (*e == '0')
            zc++;
          else
            zc = 0;
          e++;
        }
        int len = e - b - (*e || zc >= BIG ? zc : 0);
        if (len > 0) {
          unsigned long h = 1469598103934665603UL + (idx > 0);
          for (int i = 0; i < len; i++) h = (h ^ b[i]) * 1099511628211UL;
          h ^= h >> 29;
          h *= 0xbf58476d1ce4e5b9UL;
          h ^= h >> 32;
          unsigned long k = h & (HS - 1);
          while (ht[k] && ht[k] != h) k = (k + 1) & (HS - 1);
          if (!ht[k]) {
            ht[k] = h;
            dist[idx > 0]++;
            if (idx == 0 && getenv("W")) fprintf(stderr, "%.*s\n", len, b);
            if (len > mxc) mxc = len;
          }
        }
        if (!*e) break;
        while (*e == '0') e++;
        b = e;
        idx++;
        if (!*b) break;
      }
      if (cyc >= nx) {
        nx *= 2;
        printf("cycles %ld: first clusters %ld, later clusters %ld, longest %d\n", cyc, dist[0], dist[1], mxc);
        fflush(stdout);
      }
    }
    memset(t + lo, 0, hi - lo + 2);
    cyc++;
    if (ev && cyc % ev == 0) printf("P %s\n", P);
    if (n > 4000) {
      strcpy(P, ST);
      r = 1;
    }
  }
  printf("cycles %ld halts %ld longest %ld mean length %.0f even gaps %ld\n", cyc, halts, maxL, (double)len / cyc, odd);
}
