// pump: lemma odds by pumping. How often does a machine halt when one repeated word of a reachable tape
// is made longer or shorter by k copies?
//
// usage: pump MACHINE T0 NSNAP H SEED K1,K2,...   (K = signed number of copies; 0 = unchanged control)
//
// 1. Run MACHINE from blank tape for T0 steps; take NSNAP snapshots at random times in [T0/2, T0].
// 2. In each snapshot list the pump sites: maximal repetitions u^n (u primitive, |u| = p <= 12, n >= 3,
//    length >= 6) that do not contain the head cell.
// 3. For each snapshot and each K: pick a random site, make it u^(n+K) (K < 0 needs n+K >= 2), shifting the
//    side of the tape beyond the site, and run H steps. Record halts and the time to halt.
// A site keeps every residue of its own copy count that divides K, so K = 12 or 60 keeps residues mod 2, 3, 4,
// 6, 12 (and 5 for 60) of every unary or block count, while K = 1 breaks them.
// Output: one JSON line.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int NS[6][2], WR[6][2], MV[6][2];
static void parse(const char *s) {
  for (int q = 0; q < 6; q++)
    for (int y = 0; y < 2; y++) {
      const char *c = s + q * 7 + y * 3;
      if (c[2] == '-') { NS[q][y] = -1; WR[q][y] = 1; MV[q][y] = 1; continue; }
      WR[q][y] = c[0] - '0'; MV[q][y] = c[1] == 'R' ? 1 : -1; NS[q][y] = c[2] - 'A';
    }
}
static uint64_t rs;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

#define SZ (1 << 26)
static unsigned char *tape, *work;

// returns steps to halt or -1; tracks visited range
static long long visits;  // end visits: moves onto the leftmost or rightmost visited cell, counted once per arrival
static long long run(unsigned char *t, long long *h, int *q, long long n, long long *lo, long long *hi) {
  long long H = *h; int Q = *q; long long L = *lo, R = *hi; int edge = 1;
  for (long long i = 0; i < n; i++) {
    if (H <= L || H >= R) { if (!edge) { visits++; edge = 1; } } else edge = 0;
    int y = t[H];
    int nq = NS[Q][y];
    if (nq < 0) { *h = H; *q = Q; *lo = L; *hi = R; return i; }
    t[H] = WR[Q][y]; H += MV[Q][y]; Q = nq;
    if (H < L) { L = H; if (L < 2) { *h = H; *q = Q; *lo = L; *hi = R; return -2; } }
    if (H > R) { R = H; if (R > SZ - 3) { *h = H; *q = Q; *lo = L; *hi = R; return -2; } }
  }
  *h = H; *q = Q; *lo = L; *hi = R; return -1;
}

typedef struct { int len; long long head; int q; unsigned char *c; } Snap;
typedef struct { long long s; int p, len; } Site;

static int primitive(const unsigned char *u, int p) {
  for (int d = 1; d < p; d++) {
    if (p % d) continue;
    int ok = 1;
    for (int i = d; i < p && ok; i++) if (u[i] != u[i - d]) ok = 0;
    if (ok) return 0;
  }
  return 1;
}

static Site *sites; static int nsites, capsites;
static int pallow[13] = {1,1,1,1,1,1,1,1,1,1,1,1,1};
static void find_sites(Snap *S) {
  nsites = 0;
  for (int p = 1; p <= 12; p++) {
    if (!pallow[p]) continue;
    int i = 0;
    while (i + p < S->len) {
      if (S->c[i] != S->c[i + p]) { i++; continue; }
      int j = i;
      while (j + p < S->len && S->c[j] == S->c[j + p]) j++;
      int len = j - i + p;  // repetition [i, j+p)
      if (len >= 3 * p && len >= 6 && primitive(S->c + i, p)) {
        if (!(S->head >= i && S->head < i + len)) {
          if (nsites == capsites) { capsites = capsites * 2 + 1024; sites = realloc(sites, capsites * sizeof(Site)); }
          sites[nsites++] = (Site){i, p, len};
        }
      }
      i = j + 1;
    }
  }
}

#define MAXK 16
int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage\n"); return 1; }
  parse(argv[1]);
  long long T0 = (long long)atof(argv[2]); int NSNAP = atoi(argv[3]); long long HH = (long long)atof(argv[4]);
  rs = strtoull(argv[5], 0, 10) * 2654435761ULL + 88172645463325252ULL;
  int K[MAXK], nk = 0;
  for (char *t = strtok(argv[6], ","); t && nk < MAXK; t = strtok(0, ",")) K[nk++] = atoi(t);
  if (getenv("PSET")) { for (int p = 0; p <= 12; p++) pallow[p] = 0; char b[64]; strncpy(b, getenv("PSET"), 63); b[63] = 0; for (char *t = strtok(b, ","); t; t = strtok(0, ",")) pallow[atoi(t)] = 1; }
  tape = calloc(SZ, 1); work = calloc(SZ, 1);
  long long *times = malloc(sizeof(long long) * NSNAP);
  for (int i = 0; i < NSNAP; i++) times[i] = T0 / 2 + (long long)(rnd() % (uint64_t)(T0 / 2 + 1));
  for (int i = 0; i < NSNAP; i++) for (int j = i + 1; j < NSNAP; j++) if (times[j] < times[i]) { long long x = times[i]; times[i] = times[j]; times[j] = x; }
  Snap *S = calloc(NSNAP, sizeof(Snap));
  long long h = SZ / 2, lo = h, hi = h, now = 0; int q = 0;
  for (int i = 0; i < NSNAP; i++) {
    long long r = run(tape, &h, &q, times[i] - now, &lo, &hi);
    if (r != -1) { printf("{\"machine\":\"%s\",\"error\":\"real run %s at %lld\"}\n", argv[1], r == -2 ? "overflow" : "halts", now + (r < 0 ? 0 : r)); return 0; }
    now = times[i];
    S[i].len = hi - lo + 1; S[i].head = h - lo; S[i].q = q;
    S[i].c = malloc(S[i].len); memcpy(S[i].c, tape + lo, S[i].len);
  }
  long long n[MAXK] = {0}, halt[MAXK] = {0}, b[MAXK][4] = {{0}}, skip[MAXK] = {0};
  long long hp[MAXK][13] = {{0}}, np_[MAXK][13] = {{0}}, vis[MAXK] = {0};
  double sitemean = 0;
  printf("{\"machine\":\"%s\",\"T0\":%lld,\"H\":%lld,\"width\":%d,\"halts\":[", argv[1], T0, HH, S[NSNAP - 1].len);
  int first = 1;
  for (int i = 0; i < NSNAP; i++) {
    find_sites(&S[i]); sitemean += nsites;
    for (int a = 0; a < nk; a++) {
      int k = K[a];
      long long base = SZ / 2 - S[i].head;
      memcpy(work + base, S[i].c, S[i].len);
      long long hh = SZ / 2, L = base, R = base + S[i].len - 1; int qq = S[i].q;
      Site st = {0, 0, 0}; long long dist = 0;
      if (k != 0) {
        if (!nsites) { skip[a]++; continue; }
        int tries = 0;
        do { st = sites[rnd() % nsites]; tries++; } while (k < 0 && st.len / st.p + k < 2 && tries < 200);
        if (k < 0 && st.len / st.p + k < 2) { skip[a]++; continue; }
        long long s = base + st.s, d = (long long)(k < 0 ? -k : k) * st.p;
        int right = st.s > S[i].head;
        dist = right ? st.s - S[i].head : S[i].head - (st.s + st.len - 1);
        if (k > 0) {
          if (right) { memmove(work + s + d, work + s, R - s + 1); for (long long x = 0; x < d; x++) work[s + x] = work[s + d + (x % st.p)]; R += d; }
          else { memmove(work + L - d, work + L, s - L); for (long long x = 0; x < d; x++) work[s - d + x] = work[s + (x % st.p)]; L -= d; }
        } else {
          if (right) { memmove(work + s, work + s + d, R - (s + d) + 1); memset(work + R - d + 1, 0, d); R -= d; }
          else { memmove(work + L + d, work + L, s - L); memset(work + L, 0, d); L += d; }
        }
      }
      visits = 0;
      long long r = run(work, &hh, &qq, HH, &L, &R);
      vis[a] += visits;
      memset(work + L, 0, R - L + 1);
      n[a]++; if (st.p) np_[a][st.p]++;
      if (r >= 0) {
        halt[a]++; if (st.p) hp[a][st.p]++;
        b[a][r < 1000 ? 0 : r < 100000 ? 1 : r < 10000000 ? 2 : 3]++;
        printf("%s[%d,%d,%d,%d,%lld,%lld]", first ? "" : ",", i, k, st.p, st.len / (st.p ? st.p : 1), dist, r); first = 0;
      } else if (r == -2) skip[a]++;
    }
  }
  printf("],\"sites_mean\":%.1f,\"fam\":{", sitemean / NSNAP);
  for (int a = 0; a < nk; a++) {
    printf("%s\"%d\":{\"n\":%lld,\"halt\":%lld,\"visits\":%lld,\"skip\":%lld,\"t\":[%lld,%lld,%lld,%lld],\"byp\":[", a ? "," : "", K[a], n[a], halt[a], vis[a], skip[a], b[a][0], b[a][1], b[a][2], b[a][3]);
    for (int p = 1; p <= 12; p++) printf("%s[%lld,%lld]", p > 1 ? "," : "", np_[a][p], hp[a][p]);
    printf("]}");
  }
  printf("}}\n");
  return 0;
}
