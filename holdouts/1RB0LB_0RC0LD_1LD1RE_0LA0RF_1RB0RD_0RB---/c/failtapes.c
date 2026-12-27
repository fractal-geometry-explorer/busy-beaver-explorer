// failtapes.c: tapes from which the word pass of the 1RB0LB_0RC0LD family (c/deficit.c) does meet 111.
//
// A tape is a word of blocks 000, 100, 1010 closed by a last 1; the machine starts it at 0^inf A> 1 0 word 0^inf.
// Its age is the number of rounds between the first round that reaches the word's end (so that no part of the word is
// still untouched) and the round that meets 111.  Counts are kept as 2^e - c, as in c/deficit.c.
//
// usage: gcc -O3 -march=native -o failtapes failtapes.c -lm
//   ./failtapes all BLOCKS PART PARTS SHOW   every tape of BLOCKS blocks with number = PART mod PARTS, 25 rounds each:
//                                            how many meet 111 at each age; prints the tapes with age >= SHOW
//   ./failtapes climb SEED SECONDS           looks for tapes with a high age: 200 tapes, changed at random, keeping a
//                                            change when the age stays at the current level or above; one level at a time
//   ./failtapes flip SEED SECONDS            the machine's own word after 60 to 299 rounds, up to 20 digit blocks
//                                            switched (000 <-> 100), 200 rounds to settle, then 1,000 rounds watched
//   ./failtapes age WORD                     the age of one tape
// With -t before the mode, 11100 is no failure: each visit to it is made by running 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---
// itself, cell by cell, and only a halt of that machine counts.  Such tapes are rare, so `-t climb SEED SECONDS FILE`
// takes its first tapes from a file of lines "age A WORD", as `-t all` prints them.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
enum { N = 1 << 20, BLOCKS = 1000, CHAINS = 200 };
static uint8_t T[N], W[4 * BLOCKS + 8];
static long F, E, stop, nblk, blk[N / 3];  // the word is T[F..E); where the last pass stopped; its blocks
static uint64_t seed;
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1DULL; }

enum { OK, HALT, UNKNOWN, OVER };  // 1111 halts, 11100 has no proved rule (it halts the machine's two sisters)
static int through;                // -t
static int visit(long p) {         // one visit to the cells from p on: enter in state C, leave in state A at p - 2
  static const int M[6][2][3] = {{{1, 1, 1}, {0, -1, 1}}, {{0, 1, 2}, {0, -1, 3}}, {{1, -1, 3}, {1, 1, 4}},
                                 {{0, -1, 0}, {0, 1, 5}}, {{1, 1, 1}, {0, 1, 3}}, {{0, 1, 1}, {-1, 0, 0}}};
  long q = p; int st = 2; uint8_t left = T[p - 1];
  T[p - 1] = 0;  // the cell left of the stream holds 0 during a visit
  for (long n = 0; n < 100000000; n++) {
    if (q < p - 1) { T[p - 1] = left; return OK; }
    if (q + 8 >= N) break;
    const int *m = M[st][T[q]];
    if (m[0] < 0) return HALT;
    T[q] = m[0]; q += m[1]; st = m[2];
    if (q + 1 > E) E = q + 1;
  }
  return OVER;
}
static long njunk, narrow;         // junk stops (a 1 written just left of a 1); those not one block after a doubler
static int pass(void) {
  F -= 2; T[F] = 1; T[F + 1] = 0;
  long p = F, e = 0, c = 0; char k1 = 0, k2 = 0;  // the last two blocks read: d digit, D doubler
  nblk = 0;
  while (!(e < 62 && c == 1L << e)) {
    if (p + 8 >= N || F < 8 || c > 1L << 40) return OVER;
    uint8_t *w = T + p;
    if (!w[0]) {
      w[0] = 1; c++;
      if (e < 62 && c == 1L << e && w[1]) { njunk++; narrow += k1 != 'D'; }
      continue;
    }
    if (!w[2]) { blk[nblk++] = p; w[0] = e && !(c & 1); w[1] = 0; if (e) { e--; c /= 2; } p += 3; k1 = k2; k2 = 'd'; }
    else if (!w[1] && !w[3]) { e++; c *= 2; p += 4; k1 = k2; k2 = 'D'; }
    else if (!w[1]) { w[0] = w[2] = 0; w[3] = 1; c++; }
    else if (w[3]) return HALT;
    else if (w[4]) { w[1] = 0; c++; }
    else if (!through) return UNKNOWN;
    else { int x = visit(p); if (x) return x; c++; }
  }
  stop = p;
  if (p + 4 > E) E = p + 4;
  while (E > F && !T[E - 1]) E--;
  return OK;
}
static void clear(void) { memset(T + F - 8, 0, E - F + 64); F = N / 2; }

static int age(const uint8_t *w, long len, int rounds) {  // -1: no 111 in time, or before the end was reached
  clear(); E = F + len; memcpy(T + F, w, len);
  long end = E; int reached = -1;
  for (int r = 0; r < rounds + (reached < 0 ? 0 : reached); r++) {
    int x = pass();
    if (x == OVER) return -1;
    if (reached < 0 && x == OK && stop >= end - 1) reached = r;
    if (x) return reached < 0 ? -1 : r - reached;
  }
  return -1;
}
static long build(const uint8_t *k, int n) {
  long len = 0;
  for (int i = 0; i < n; i++) { W[len++] = k[i] > 0; W[len++] = 0; if (k[i] == 2) W[len++] = 1; W[len++] = 0; }
  W[len++] = 1;
  return len;
}
static void show(long len) { for (long i = 0; i < len; i++) putchar('0' + W[i]); puts(""); }

static void all(int n, long part, long parts, int least) {
  long total = 1, hist[25] = {0}, runs = 0; uint8_t k[BLOCKS];
  for (int i = 0; i < n; i++) total *= 3;
  for (long x = part; x < total; x += parts, runs++) {
    long y = x; for (int i = 0; i < n; i++, y /= 3) k[i] = y % 3;
    long len = build(k, n); int t = age(W, len, 25);
    if (t >= 0) { hist[t]++; if (t >= least) { printf("age %d ", t); show(len); } }
  }
  printf("%ld tapes of %d blocks, met 111 at age:", runs, n);
  for (int i = 0; i < 25; i++) if (hist[i]) printf(" %d:%ld", i, hist[i]);
  puts("");
}

static int change(uint8_t *k, int n) {
  for (int m = rnd() % 6 ? 1 + rnd() % 3 : 5; m > 0; m--) {
    int op = rnd() % 8, x = rnd() % n, y = x + 1 + rnd() % 3;
    if (op < 3) { if (k[x] < 2) k[x] ^= 1; }
    else if (op < 5) { if (y < n) { uint8_t z = k[x]; k[x] = k[y]; k[y] = z; } }
    else if (op == 5) k[x] = rnd() % 3;
    else if (op == 6) { if (n < BLOCKS - 10) { memmove(k + x + 1, k + x, n - x); k[x] = rnd() % 3; n++; } }
    else if (n > 4) { memmove(k + x, k + x + 1, n - x - 1); n--; }
  }
  return n;
}
static void climb(double secs, FILE *first) {
  static uint8_t g[CHAINS][BLOCKS], k[BLOCKS]; static int gn[CHAINS], gt[CHAINS];
  clock_t t0 = clock(); double lp = 0;
  for (int c = 0; c < CHAINS && first;) {
    char w[4 * BLOCKS + 8]; int t, n = 0;
    if (fscanf(first, "age %d %4000s ", &t, w) != 2) { rewind(first); if (!c) return; continue; }
    if (t < 1) continue;
    for (char *p = w; p[1]; p += k[n++] == 2 ? 4 : 3) k[n] = p[0] == '0' ? 0 : p[2] == '1' ? 2 : 1;
    memcpy(g[c], k, n); gn[c] = n; gt[c++] = t;
  }
  for (int c = 0; c < CHAINS && !first;) {
    int n = 0, e = 1 + rnd() % 4, pd = 15 + rnd() % 30;
    while (n < e) k[n++] = 2;
    while ((e > 0 || rnd() % 3) && n < 200) if ((int)(rnd() % 100) < pd) { k[n++] = 2; e++; } else { k[n++] = rnd() & 1; if (e) e--; }
    int t = age(W, build(k, n), 41);
    if (t >= 1) { memcpy(g[c], k, n); gn[c] = n; gt[c++] = t; }
  }
  for (int lev = 1; (double)(clock() - t0) / CLOCKS_PER_SEC < secs;) {
    int up = 0, best = 0;
    for (int c = 0; c < CHAINS; c++) {
      for (int q = 0; q < 60; q++) {
        memcpy(k, g[c], gn[c]); int n = change(k, gn[c]), t = age(W, build(k, n), lev + 40);
        if (t >= lev) { memcpy(g[c], k, n); gn[c] = n; gt[c] = t; }
      }
      up += gt[c] > lev; if (gt[c] > gt[best]) best = c;
    }
    if (!up) continue;
    lp += log10((double)up / CHAINS);
    printf("age > %d: share %.2f of the last level, 10^%.2f in all; highest %d ", lev++, (double)up / CHAINS, lp, gt[best]);
    show(build(g[best], gn[best])); fflush(stdout);
    for (int c = 0; c < CHAINS; c++) while (gt[c] < lev) { int d = rnd() % CHAINS; if (gt[d] >= lev) { memcpy(g[c], g[d], gn[d]); gn[c] = gn[d]; gt[c] = gt[d]; } }
  }
}

static void flip(double secs) {
  clock_t t0 = clock(); long runs = 0, rounds = 0, met = 0;
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
    clear(); E = F + 1; T[F] = 1;
    for (int r = 60 + rnd() % 240; r > 0; r--) pass();
    for (int i = 1 + rnd() % 20; i > 0; i--) { long q = rnd() % nblk; if (q >= 20) T[blk[q]] ^= 1; }
    long j = 0, o = 0; runs++;
    for (int r = 0; r < 1200; r++) {
      if (r == 200) { j = njunk; o = narrow; }
      if (pass()) { met += r >= 200; if (r < 200) { j = njunk; o = narrow; } break; }
      rounds += r >= 200;
    }
    njunk -= j; narrow -= o; static long J, O; J += njunk; O += narrow; njunk = narrow = 0;
    if ((double)(clock() - t0) / CLOCKS_PER_SEC >= secs) printf("%ld tapes, %ld rounds: %ld met 111; %ld junk stops, %ld of them not one block after a doubler\n", runs, rounds, met, J, O);
  }
}

int main(int argc, char **argv) {
  F = N / 2; E = F + 1;
  if (argc > 1 && !strcmp(argv[1], "-t")) { through = 1; argc--; argv++; }
  if (argc == 6 && !strcmp(argv[1], "all")) all(atoi(argv[2]), atol(argv[3]), atol(argv[4]), atoi(argv[5]));
  else if ((argc == 4 || argc == 5) && !strcmp(argv[1], "climb")) {
    seed = atol(argv[2]) * 0x9E3779B97F4A7C15ULL + 1; climb(atof(argv[3]), argc == 5 ? fopen(argv[4], "r") : NULL);
  }
  else if (argc == 4 && !strcmp(argv[1], "flip")) { seed = atol(argv[2]) * 0x9E3779B97F4A7C15ULL + 1; flip(atof(argv[3])); }
  else if (argc == 3 && !strcmp(argv[1], "age") && strlen(argv[2]) < sizeof W) {
    long len = strlen(argv[2]); for (long i = 0; i < len; i++) W[i] = argv[2][i] == '1';
    printf("%d\n", age(W, len, 1000));
  } else { fprintf(stderr, "usage: see the head of this file\n"); return 2; }
}
