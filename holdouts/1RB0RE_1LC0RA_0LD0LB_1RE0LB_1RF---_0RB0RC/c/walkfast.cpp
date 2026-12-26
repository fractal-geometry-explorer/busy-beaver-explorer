// walkfast: the walk of lean/Walk.lean (`next`), iterated fast, for 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC and the two
// holdouts with the same table.  One round = one event in tail Q (a push, or a continue with the P event after it).
//
// Until k has 100 bits every event is done exactly on 128-bit integers, with the conditions of `next` (room in the segment,
// long enough tail).  After that a round halves k or multiplies it by 5/2, with a small constant that depends on the
// companion only, so 27 rounds need only the lowest 27 bits of k: they are done on those, and k is updated once.  The
// segment has about as many ones as k at its push, so it cannot run out before 2^64 ticks; the program stops if k ever comes
// back below 100 bits or a segment ticks 2^60 times.
//
// usage: g++ -O3 -march=native -o walkfast walkfast.cpp && ./walkfast A|E|D ROUNDS [EVERY]
//        A: the machine itself, E: 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA, D: 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB
//        EVERY: print k mod 10^9+7 and the companion every EVERY rounds (a multiple of 27), to compare with py/walk_lean.py
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64;
static long long X, a, b; static int h; static u64 ticks = 0, pushes = 0, conts = 0, run = 0, maxrun = 0, maxticks = 0;
static bool exact = true; static i128 Xx;
static void leave(const char*w, u64 r){ printf("the walk leaves the map after %llu rounds: %s\n", (unsigned long long)r, w); exit(1); }
static u64 R = 0;
static inline void comp(){                    // the companion's step
  if (a >= 4) { a -= 4; b += 2; return; }
  if (exact) { if (Xx < 4) leave("segment used up", R); Xx -= 4; }
  ticks++;
  if (a == 2) { a = 2*b - 2; b = 3; } else { a = 2*b - 4; b = 2; }
}
static inline i128 fl2(i128 v){ return v >> 1; }
static inline void round_(i128 &k){           // one event in tail Q, and the P event after a continue
  int kd = a == 0 ? 2 : a == 2 ? 1 : 0;
  if ((h == 1) == (kd != 2)) {
    if (exact && k < 2) leave("tail too short", R);
    comp(); i128 c = 5*k + (kd == 0 ? 11 : 9); conts++; if (run > maxrun) maxrun = run; run = 0;
    int k2 = a == 0 ? 2 : a == 2 ? 1 : 0; comp();
    int par = (int)(c & 1);
    if (k2 == 0) { h = par; k = fl2(c - 2); } else if (k2 == 1) { h = !par; k = fl2(c - 3); } else { h = !par; k = fl2(c - 1); }
  } else {
    if (exact) { if (k < (kd == 2 ? 4 : 5)) leave("tail too short", R); comp(); Xx = 4*k - (kd == 0 ? 8 : kd == 1 ? 10 : 6); }
    if (ticks > maxticks) maxticks = ticks;
    ticks = 0; pushes++; run++;
    int par = (int)(k & 1);
    if (kd == 2) { h = par; k = fl2(k - 4); } else { h = !par; k = fl2(k - 5); }
    a = 0; b = 3;
    if (exact && h == 1 && k == 5) { printf("FATAL tail after %llu rounds: the machine halts\n", (unsigned long long)R); exit(0); }
  }
}
int main(int argc, char**argv){
  char st = argv[1][0]; u64 N = strtoull(argv[2], 0, 10), ev = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
  i128 k;
  if (st == 'A') { Xx = 397; a = 0; b = 3; h = 0; k = 48; }
  else if (st == 'D') { Xx = 434; a = 0; b = 3; h = 0; k = 53; }
  else { Xx = 6; a = 12; b = 2; comp(); h = 1; k = 33; }            // the state after P 69: c odd gives two ones, k = (69-2)/2
  while (R < N && (k < ((i128)1 << 100) || R % 27)) { round_(k); R++; }
  printf("exact part: %llu rounds, k has %d bits\n", (unsigned long long)R, k ? 128 - __builtin_clzll((u64)(k >> 64)) : 0);
  exact = false;
  std::vector<u64> v((size_t)(N * 0.2 / 64) + 1000000 / 64 + 100, 0); size_t n = 2; v[0] = (u64)k; v[1] = (u64)(k >> 64);
  size_t minbits = (size_t)-1; double low = 1e9; u64 lowr = 0;
  const u64 mask = (1ull << 27) - 1;
  while (R < N) {
    i128 lo = v[0] & mask; u64 m = 1, c0 = conts;
    for (int i = 0; i < 27; i++) round_(lo);
    for (u64 i = conts - c0; i; i--) m *= 5;
    // k := (k >> 27) * m + lo, lo signed
    u128 carry = 0; i128 add = lo;
    for (size_t i = 0; i < n; i++) {
      u64 w = (v[i] >> 27) | (i + 1 < n ? v[i + 1] << 37 : 0);
      u128 t = (u128)w * m + (u64)carry; v[i] = (u64)t; carry = t >> 64;
    }
    if ((u64)carry) v[n++] = (u64)carry;
    for (size_t i = 0; add != 0 && i < n; i++) {                  // add the signed rest
      i128 t = (i128)v[i] + (i128)(u64)add; v[i] = (u64)t; add = (add >> 64) + (t >> 64);
    }
    while (n > 1 && !v[n - 1]) n--;
    if (n + 2 > v.size()) v.resize(v.size() * 3 / 2);
    R += 27;
    size_t bits = 64 * n - __builtin_clzll(v[n - 1]);
    if (bits < 100) { printf("k is back below 100 bits after %llu rounds\n", (unsigned long long)R); return 1; }
    if (ticks >> 60) { printf("2^60 ticks\n"); return 1; }
    if (R > 10000 && (double)bits / R < low) { low = (double)bits / R; lowr = R; }
    if (ev && R % ev == 0) { u64 r = 0; for (size_t i = n; i--;) r = (u64)((((u128)r << 64) | v[i]) % 1000000007u);
      printf("%llu %d %lld %lld %llu %zu\n", (unsigned long long)R, h, a, b, (unsigned long long)r, bits); }
  }
  printf("%c: %llu rounds, %llu pushes, %llu continues; k has %zu bits; at most %llu pushes in a row, %llu ticks of one segment; "
         "after round 10,000 k never had fewer than %.4f bits per round (round %llu)\n", st, (unsigned long long)R,
         (unsigned long long)pushes, (unsigned long long)conts, 64 * n - __builtin_clzll(v[n - 1]), (unsigned long long)maxrun,
         (unsigned long long)maxticks, low, (unsigned long long)lowr);
}
