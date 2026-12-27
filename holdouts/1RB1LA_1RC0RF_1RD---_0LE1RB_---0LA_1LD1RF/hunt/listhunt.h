// The block-length map of ../README.md, a whole word of moves per table lookup.
//
// State: a list b[lo..hi] of numbers (block length minus 1) and a pointer i; b[lo-1] = -1 stands for the empty list to
// the left.  A move at a = b[i], q = a/2:   a odd:        b[i-1] += q+1, b[i] = q,   i--
//                                           a even >= 4:  b[i-1] += q+4, b[i] = q-2, i = hi
//                                           a = 2, i = hi: b[i-1] += 5, drop b[hi], i = hi
//                                           a = 0, i = hi: drop b[hi], add 6 to b[hi] and move there, but b[hi] ends 1 lower.
//                                                          (two moves; needs b[hi-1] >= 16)
// Any other case is left to the caller.
//
// The table: x0, x1, x2 are the three rightmost numbers.  Write x1 = 2^K1 B + r1, x2 = 2^K2 C + r2, and x0 = 2^K0 A + r0
// if x0 >= SMALL (else x0 itself is part of the index and A = 0).  While every parity met is fixed by the index, all numbers
// stay linear in A, B, C, so the index chooses a whole word of moves, whose effect is one linear map.  A word starts with
// i = hi and ends with i = hi or with i on the fourth number, to which it only adds.  The bounds on x0, x1, x2 rule out
// the small cases for every number that is not known exactly.
#pragma once
#include <cstdint>
#include <vector>
typedef unsigned long long u64;

namespace listhunt {
const int K0 = 5, K1 = 4, K2 = 3, SMALL = 4 << K0;

struct Word { int16_t p0, p1, q1, p2, q2, r2, p3, q3, r3, k0, k1, k2, k3; uint8_t n, drop, out, pad[3]; };
struct Form { int a, b, c, k; };   // a A + b B + c C + k
static Form operator+(Form x, Form y) { return {x.a + y.a, x.b + y.b, x.c + y.c, x.k + y.k}; }

static std::vector<Word> makeTable() {
  std::vector<Word> T(size_t(SMALL + (1 << K0)) << (K1 + K2));
  for (size_t j = 0; j < T.size(); j++) {
    int r2 = j & ((1 << K2) - 1), r1 = (j >> K2) & ((1 << K1) - 1), r0 = j >> (K1 + K2);
    Form x[4] = {r0 < SMALL ? Form{0, 0, 0, r0} : Form{1 << K0, 0, 0, r0 - SMALL}, {0, 1 << K1, 0, r1}, {0, 0, 1 << K2, r2},
                 {0, 0, 0, 0}};
    int n = 0, i = 0, top = 0;   // i counts from the right end; top = 1 once b[hi] is dropped
    auto save = [&] {
      auto s = [](int v) { return (int16_t)v; };
      T[j] = {s(x[0].a), s(x[1].a), s(x[1].b), s(x[2].a), s(x[2].b), s(x[2].c), s(x[3].a), s(x[3].b), s(x[3].c), s(x[0].k),
              s(x[1].k), s(x[2].k), s(x[3].k), (uint8_t)n, (uint8_t)top, (uint8_t)(i == 3), {0, 0, 0}};
    };
    while (i < 3 && !((x[i].a | x[i].b | x[i].c) & 1)) {
      int less = 0;
      if (top == 0 && i == 0 && !x[0].a && (x[0].k == 0 || x[0].k == 2)) {   // x0 is known: drop it
        n++; i = top = 1;
        if (x[0].k == 2) { x[1].k += 5; save(); continue; }
        if ((x[1].a | x[1].b) & 1) break;
        x[1].k += 6; less = 1;
      }
      int odd = x[i].k & 1;
      Form q = {x[i].a / 2, x[i].b / 2, x[i].c / 2, (x[i].k - odd) / 2};
      x[i + 1] = x[i + 1] + q + Form{0, 0, 0, odd ? 1 : 4};
      x[i] = q + Form{0, 0, 0, (odd ? 0 : -2) - less};
      i = odd ? i + 1 : top; n++;
      if (i == top || i == 3) save();
    }
  }
  return T;
}

struct List { u64* b; int lo, hi, i; u64 m, expo; };   // m: moves done, expo: moves that made a new leftmost number

// Do moves from a state with i = hi until m >= stop (it may pass stop by one word and one walk), lo < low, or a case that
// the table does not cover.
static void words(const Word* T, List& L, u64 stop, int low) {
  u64* b = L.b; int lo = L.lo, hi = L.hi, i = hi; u64 m = L.m, expo = L.expo;
  if (hi - lo < 3) return;
  u64 x0 = b[hi], x1 = b[hi - 1], x2 = b[hi - 2], x3 = b[hi - 3];
  auto store = [&] { b[hi] = x0; b[hi - 1] = x1; b[hi - 2] = x2; b[hi - 3] = x3; };
  while (true) {
    if (__builtin_expect((x1 >> K1) < 32 || (x2 >> K2) < 32 || m >= stop, 0)) { store(); break; }
    bool small = x0 < SMALL;
    u64 top = small ? x0 : SMALL + (x0 & ((1 << K0) - 1)), A = small ? 0 : x0 >> K0, B = x1 >> K1, C = x2 >> K2;
    const Word& w = T[top << (K1 + K2) | (x1 & ((1 << K1) - 1)) << K2 | (x2 & ((1 << K2) - 1))];
    m += w.n;
    x0 = A * w.p0 + w.k0;
    x1 = A * w.p1 + B * w.q1 + w.k1;
    x2 = A * w.p2 + B * w.q2 + C * w.r2 + w.k2;
    x3 += A * w.p3 + B * w.q3 + C * w.r3 + w.k3;
    if (!(w.drop | w.out)) continue;
    store();
    i = hi - 3;
    hi -= w.drop;
    if (w.out) {   // walk on, one move at a time
      while (true) {
        u64 a = b[i], q = a >> 1, odd = a & 1;
        if (__builtin_expect(!(a & ~2ull), 0)) goto end;
        b[i - 1] += q + 4 - 3 * odd; b[i] = q - 2 + 2 * odd; m++;
        if (i == lo) { expo++; b[--lo - 1] = ~0ull; }
        if (!odd) break;
        i--;
      }
    }
    i = hi;
    if (hi - lo < 3 || lo < low) break;
    x0 = b[hi]; x1 = b[hi - 1]; x2 = b[hi - 2]; x3 = b[hi - 3];
  }
end:
  L = {b, lo, hi, i, m, expo};
}
}
