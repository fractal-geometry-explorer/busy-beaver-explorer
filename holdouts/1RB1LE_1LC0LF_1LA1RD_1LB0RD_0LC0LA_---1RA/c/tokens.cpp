// Token simulator of 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA, the C++ version of ../py/tokens.py: see there for the
// frames, the rules and the jumps, which are proved in ../lean.  It prints every time the word right of the head is used
// up; the step counts are lower bounds.
//
//   g++ -O2 -o tokens tokens.cpp -lgmpxx -lgmp && ./tokens SECONDS
#include <gmpxx.h>

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>

typedef mpz_class Z;
typedef std::vector<long> Word;

struct Halt {};

static Word L, R;  // near end last
static long p = 0;

static long pop(Word &v, long missing) {
  if (v.empty()) return missing;
  long x = v.back();
  v.pop_back();
  return x;
}

static void step() {
  long b = pop(R, 1), x = pop(R, 0);
  if (b >= 2) {
    L.insert(L.end(), p, 0);
    L.push_back(b - 2);
    p = 3 + x;
    return;
  }
  long w = p ? p + 1 : 1, k = 3 + x;
  while (true) {
    while (!L.empty() && L.back() == 0) {
      L.pop_back();
      w++;
    }
    k++;
    for (long i = 0; i < (w - 1) / 2; i++) {
      R.push_back(k);
      k = 1;
    }
    if (w % 2 == 0) {
      R.push_back(k);
      if (!L.empty()) L.back()--;
      p = 0;
      return;
    }
    if (!L.empty() && L.back() == 1) {
      if (L.size() == 1 || L[L.size() - 2] != 0) throw Halt();
      L.pop_back();
      p = k + 1;
      return;
    }
    R.push_back(k);
    k = 1;
    if (L.empty() || L.back() >= 3) {
      if (!L.empty()) L.back() -= 3;
      p = 1;
      return;
    }
    L.pop_back();
    w = 1;
  }
}

static long digit(long b) { return b % 4 == 1 ? b >> 2 : -1; }
static long bits(const Z &x) { return x == 0 ? 0 : (long)mpz_sizeinbase(x.get_mpz_t(), 2); }
static Z pow2(long k) { return Z(1) << k; }

// min(cap, trips that R[0..i] can make before its far end matters)
static Z horizon(long i, const Z &cap) {
  if (i < 2 || cap <= 0) return 0;
  long d = digit(R[i]);
  if (d < 0) return 0;
  Z t = 0;
  while (i >= 2) {
    long c = digit(R[i - 1]);
    if (c < 0) break;
    if (c > 0) {
      Z room = cap - t, q = (((room - 1) >> d) + 1) << (c - 1);
      Z s = horizon(i - 2, q) >> (c - 1);
      t += s << d;
      return std::min(t, cap);
    }
    if (d > bits(cap)) return cap;
    t += pow2(d);
    if (t >= cap) return cap;
    long e = digit(R[i - 2]);
    if (e < 0) break;
    d += e + 1;
    i -= 2;
  }
  return t;
}

// t trips
static void trips(Z t) {
  while (t > 0) {
    long d = R.back() >> 2;
    R.pop_back();
    long c = R.back() >> 2;
    R.pop_back();
    bool many = bits(t) > d;
    if (c == 0) {
      if (many) {
        t -= pow2(d);
        R.back() += 4 * (d + 1);
      } else {
        t -= 1;
        R.back() += 4;
        R.insert(R.end(), 2 * d, 1);
      }
    } else {
      Z q = many ? Z(t >> d) : Z(0);
      t -= q << d;
      if (t > 0) q += 1;
      trips(q << (c - 1));
      R.push_back(4 * c + 1);
      if (t == 0) {
        R.push_back(4 * d + 1);
        return;
      }
      t -= 1;
      R.insert(R.end(), 2 * d + 1, 1);
    }
  }
}

static Z up() {
  if (p || R.empty() || L.empty() || L.back() < 4 || digit(R.back()) < 1) return 0;
  long a = R.back() >> 2, m = L.back() >> 2;
  Z h = horizon((long)R.size() - 2, (pow2(m) - 1) << (a - 1));
  m = std::min(m, bits((h >> (a - 1)) + 1) - 1);
  if (m == 0) return 0;
  R.pop_back();
  Z t = (pow2(m) - 1) << (a - 1);
  trips(t);
  R.push_back(4 * (a + m) + 1);
  L.back() -= 4 * m;
  return t;
}

static Z down() {
  if (p || R.size() < 4 || digit(R.back()) < 2) return 0;
  long a = R.back() >> 2;
  Z top = pow2(a - 1), h = horizon((long)R.size() - 2, top - 1);
  long m = top - 1 <= h ? a - 1 : a - 1 - bits(top - h - 1);
  if (m <= 0) return 0;
  R.pop_back();
  Z t = top - pow2(a - 1 - m);
  trips(t);
  L.insert(L.end(), m, 3);
  R.push_back(4 * (a - m) + 1);
  return t;
}

static long walk() {
  if (p != 1 || R.size() < 2 || R.back() != 1 || L.empty() || L.back()) return 0;
  size_t m = 0;
  while (L.size() > m + 1 && L[L.size() - 2 - m] == 3) m++;
  if (m) {
    L.resize(L.size() - 1 - m);
    L.push_back(0);
    R[R.size() - 2] += 4 * (long)m;
  }
  return (long)m;
}

int main(int argc, char **argv) {
  double seconds = argc > 1 ? atof(argv[1]) : 60;
  clock_t t0 = clock();
  Z n = 0;
  long moves = 0;
  try {
    for (;; moves++) {
      if (moves % 256 == 0 && double(clock() - t0) / CLOCKS_PER_SEC > seconds) break;
      n += 4 * up();
      n += 4 * down();
      n += walk();
      if (R.empty() && moves > 50) {
        printf("word used up at move %ld, more than 2^%ld steps, %zu gaps, p = %ld, leftmost gap %ld\n", moves, bits(n) - 1, L.size(), p,
               L.empty() ? -1L : L[0]);
        fflush(stdout);
      }
      step();
      n += 1;
    }
  } catch (Halt &) {
    printf("HALT after more than 2^%ld steps\n", bits(n) - 1);
    return 0;
  }
  printf("no halt in 2^%ld steps\n", bits(n) - 1);
}
