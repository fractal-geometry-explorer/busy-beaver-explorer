// Rounds of the event map (lean/Events.lean, py/evmap.py) started from every number, or from random ones.
//
// After a fold the tape is `1 C> 0 1^N Z`, with Z a few short blocks.  A round runs the map from there to the next fold.
//
//   foldrounds all LO HI ROUNDS    every N in LO..HI-1 behind 8 short right sides; counts anchors that no rule covers
//   foldrounds tail COUNT SEED     COUNT random N near 2^49: how small does the block 1^m left by a `zero` event get?
//   foldrounds next N Z            the next fold from N, with one block 1^Z after `0 0` (Z = 0: none); for the check in
//                                  py/check_foldrounds.py
//
// g++ -O2 -o foldrounds foldrounds.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
typedef uint64_t u64;
static const int CAP = 400;
struct Run { int gap; u64 ones; };                       // `gap` 0s on the head's side, then `ones` 1s
struct State { Run left[CAP]; int nl; u64 m; Run right[CAP]; int nr; u64 c; };  // nearest run last
enum { GO, FOLD, UNCOVERED, FULL };
static u64 smallest;                                     // smallest block left by a `zero` event in this round

// the carrier `0 1` arrives at the right side
static int arrive(State &s) {
  for (;;) {
    if (!s.nr) { s.c = 3; return GO; }
    Run &t = s.right[s.nr - 1];
    if (t.gap == 1 && t.ones >= 2) { s.left[s.nl++] = {1, s.m}; s.m = t.ones; s.nr--; continue; }
    if (t.gap == 2) { s.c = t.ones + 3; s.nr--; return GO; }
    if (t.gap >= 3) { t.gap -= 2; s.c = 3; return GO; }
    return UNCOVERED;
  }
}
static int event(State &s) {
  if (s.nl > CAP - 8 || s.nr > CAP - 8) return FULL;
  u64 m = s.m, c = s.c;
  Run *y = s.nl ? &s.left[s.nl - 1] : nullptr;
  if (m <= 1) {
    if (y && y->gap == 1) {                              // zeroE, zeroO, oneE, oneO
      u64 a = y->ones;
      if (a % 2 == 0) {
        if (c < 2) return UNCOVERED;
        u64 v = a + m;
        s.nl--;
        if (!s.nl) s.left[s.nl++] = {1, v};
        else if (s.left[s.nl - 1].gap == 1) s.left[s.nl - 1].ones += v;
        else { s.left[s.nl - 1].gap--; s.left[s.nl++] = {1, v}; }
        s.m = c;
        return arrive(s);
      }
      s.nl--;
      s.right[s.nr++] = {1, c};
      s.c = a + 1 + m;
      s.m = 0;
      if (s.nl) {
        Run &t = s.left[s.nl - 1];
        if (t.gap == 1) { s.m = t.ones; s.nl--; } else t.gap--;
      }
      return GO;
    }
    if (c < (m == 0 ? 3u : 2u)) return UNCOVERED;        // zero, one
    int g = m == 0 ? 3 : 1;
    if (!y) s.left[s.nl++] = {g, 1};
    else if (y->gap == 2) { y->ones++; y->gap = g; }
    else { y->gap -= 2; s.left[s.nl++] = {g, 1}; }
    if (m == 0) { s.m = c - 3; smallest = std::min(smallest, s.m); } else s.m = c;
    return arrive(s);
  }
  if (m & 1) {
    if (!y) { s.c += 3 * (m / 2); s.m = 1; return FOLD; }
    u64 k = std::min<u64>(y->gap, (m - 1) / 2);          // k `odd` events at once
    y->gap -= k; s.c += 3 * k; s.m = m - 2 * k;
    if (!y->gap) { s.m += y->ones; s.nl--; }
    return GO;
  }
  if (y && y->gap <= 2) {                                // shift
    s.right[s.nr++] = {2, c};
    s.c = m - 1;
    if (y->gap == 1) { s.m = y->ones; s.nl--; } else { y->gap = 1; s.m = 0; }
    return GO;
  }
  u64 q = m == 2 ? 2 : m / 4;                            // two, split
  int g = m == 2 ? 2 : 3;
  if (!y) s.left[s.nl++] = {g, q};
  else if (y->gap == 3) { y->ones += q; y->gap = g; }
  else { y->gap -= 3; s.left[s.nl++] = {g, q}; }
  if (m == 2) { s.m = 0; s.c++; } else { s.m = m % 4; s.c += 3 * q; }
  return GO;
}
static void start(State &s, u64 n, u64 z) {
  s.nl = s.nr = 0; s.m = 1; s.c = n;
  if (z) s.right[s.nr++] = {2, z};
}
static int one_round(State &s) {
  smallest = ~0ULL;
  for (int e = 0; e < 20000; e++) if (int r = event(s)) return r;
  return FULL;
}
int main(int argc, char **argv) {
  static State s;
  if (argc == 5 && !strcmp(argv[1], "all")) {
    const u64 zs[] = {0, 3, 6, 12, 15, 18, 24, 27};
    u64 lo = atoll(argv[2]), hi = atoll(argv[3]); int rounds = atoi(argv[4]);
    long starts = 0, bad = 0, full = 0; u64 largest = 0;
    for (u64 z : zs) for (u64 n = lo; n < hi; n++) {
      start(s, n, z); starts++;
      int r = FOLD;
      for (int i = 0; i < rounds && r == FOLD; i++) r = one_round(s);
      if (r == UNCOVERED) { bad++; largest = std::max(largest, n); }
      if (r == FULL) full++;
    }
    printf("N %llu..%llu, %d rounds: %ld starts, %ld uncovered (largest N %llu), %ld cut\n", (unsigned long long)lo,
           (unsigned long long)hi - 1, rounds, starts, bad, (unsigned long long)largest, full);
  } else if (argc == 4 && !strcmp(argv[1], "tail")) {
    long count = atol(argv[2]), hist[64] = {0}, bad = 0; u64 x = 88172645463325252ULL + atoll(argv[3]);
    const u64 zs[] = {0, 3, 12, 15};
    for (long i = 0; i < count; i++) {
      x ^= x << 13; x ^= x >> 7; x ^= x << 17;
      u64 n = (1ULL << 49) + (x >> 15);
      start(s, n, zs[i & 3]);
      if (one_round(s) != FOLD) bad++;
      if (smallest == ~0ULL) continue;
      int b = 0;
      for (u64 q = n / std::max<u64>(smallest, 1); q > 1; q >>= 1) b++;
      hist[b]++;
    }
    printf("%ld rounds, %ld not finished\n", count, bad);
    for (int b = 0; b < 63; b++) {
      long c = 0;
      for (int i = b; i < 64; i++) c += hist[i];
      if (c) printf("smallest block <= N/2^%d: %ld (%.3g)\n", b, c, (double)c / count);
    }
  } else if (argc == 4 && !strcmp(argv[1], "next")) {
    start(s, atoll(argv[2]), atoll(argv[3]));
    int r = one_round(s);
    printf("%s %llu", r == FOLD ? "fold" : "uncovered", (unsigned long long)(r == FOLD ? s.c : 0));
    for (int i = s.nr - 1; r == FOLD && i >= 0; i--) printf(" %d:%llu", s.right[i].gap, (unsigned long long)s.right[i].ones);
    puts("");
  } else { fprintf(stderr, "see the comment at the top\n"); return 2; }
}
