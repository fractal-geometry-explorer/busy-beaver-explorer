// Long exact runs of the three "subtract and triple" round maps by whole blocks of rounds.
//
// The three machines (first argument):
//   0  1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD   (u, v) of lean/Macro.lean, from (3, 0)
//   1  1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE   (u, v) = (j, i), from (1, 3)
//   2  1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA   a = 2v, c = 2u or 2u + 1, from (15, 37)
// A round in family J is a subtraction (u, v) -> (3u + K, v - u + D) when u < v, a turn
// (u, v) -> (3v + KB, u - v + DB) with a change of family when u is larger, and a halt when u - v is H or H + 1.
//
// The leading digits of (u, v) force the next rounds, so a block of rounds is found on short numbers and applied to the
// long ones as one affine map; blocks are multiplied together in a balanced way (the method of the fast Euclidean
// algorithm).  A block is accepted when it ends with v >= 0 and u much larger than 3^(longest row of subtractions).
// For machine 0 that is a theorem (`follow`, lean/Sizes.lean of its folder), and lean/Blocks.lean is a proved version
// of this program; machine 1 has the same map; for machine 2 the test is only checked against round-by-round runs.
//
// build: g++ -O2 -o subtriple_blocks tools/c/subtriple_blocks.cpp -lgmpxx -lgmp
// usage: subtriple_blocks MACHINE ROUNDS SECONDS     (10^6 rounds: under a second; 10^9: about 10 minutes, 1.5 GB)
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
typedef mpz_class Z;
typedef long ll;
typedef __int128 I;
ll K[2], D[2], KB[2], DB[2], H[2];
// A block of n moves: u' = a u + b v + e, v' = c u + d v + f, ending in family J1; pre, suf, mx: rows of subtractions at
// the start, at the end and the longest; all: no turn.
struct Seg {
  Z a, b, c, d, e, f;
  ll n = 0;
  int J1 = 0;
  ll pre = 0, suf = 0, mx = 0;
  bool all = true;
};
static size_t bl(const Z &x) { return mpz_sizeinbase(x.get_mpz_t(), 2); }
// x first, then y.
Seg mul(const Seg &x, const Seg &y) {
  if (!x.n) return y;
  if (!y.n) {
    Seg r = x;
    return r;
  }
  Seg r;
  r.a = y.a * x.a + y.b * x.c;
  r.b = y.a * x.b + y.b * x.d;
  r.c = y.c * x.a + y.d * x.c;
  r.d = y.c * x.b + y.d * x.d;
  r.e = y.a * x.e + y.b * x.f + y.e;
  r.f = y.c * x.e + y.d * x.f + y.f;
  r.n = x.n + y.n;
  r.J1 = y.J1;
  r.pre = x.all ? x.n + y.pre : x.pre;
  r.suf = y.all ? y.n + x.suf : y.suf;
  r.mx = max({x.mx, y.mx, x.suf + y.pre});
  r.all = x.all && y.all;
  return r;
}
// Rounds from two short numbers, while the error bounds eu, ev of the cut-off digits cannot change the next move.
Seg base(ll u0, ll v0, int J) {
  I u = u0, v = v0, eu = 2, ev = 2, a = 1, b = 0, c = 0, d = 1, e = 0, f = 0;
  Seg r;
  int n = 0;
  ll run = 0;
  r.all = true;
  bool first = true;
  while (n < 60) {
    I df = u - v, er = eu + ev + 20;
    if (df < er && df > -er) break;
    I t;
    if (df < 0) {
      t = 3 * a;
      c -= a;
      a = t;
      t = 3 * b;
      d -= b;
      b = t;
      t = 3 * e + K[J];
      f = f - e + D[J];
      e = t;
      t = 3 * u;
      v -= u;
      u = t;
      ev += eu;
      eu *= 3;
      run++;
    } else {
      t = 3 * c;
      c = a - c;
      a = t;
      t = 3 * d;
      d = b - d;
      b = t;
      t = 3 * f + KB[J];
      f = e - f + DB[J];
      e = t;
      t = 3 * v;
      v = u - v;
      u = t;
      t = 3 * ev;
      ev += eu;
      eu = t;
      J ^= 1;
      if (first) {
        r.pre = run;
        first = false;
      }
      r.mx = max(r.mx, run);
      run = 0;
      r.all = false;
    }
    n++;
    if (a > (I)1 << 60 || a < -((I)1 << 60) || b > (I)1 << 60 || b < -((I)1 << 60) || c > (I)1 << 60 ||
        c < -((I)1 << 60) || d > (I)1 << 60 || d < -((I)1 << 60))
      break;
  }
  if (first) r.pre = run;
  r.suf = run;
  r.mx = max(r.mx, run);
  r.n = n;
  r.J1 = J;
  auto s = [](I x) { return Z((long)x); };
  r.a = s(a);
  r.b = s(b);
  r.c = s(c);
  r.d = s(d);
  r.e = s(e);
  r.f = s(f);
  return r;
}
void app(const Seg &s, Z &u, Z &v) {
  Z t = s.a * u + s.b * v + s.e;
  v = s.c * u + s.d * v + s.f;
  u = t;
}
// The block forced by the leading digits: half of the digits first, then again on the result.
Seg hg(const Z &u, const Z &v, int J) {
  size_t n = max(bl(u), bl(v));
  if (n <= 45) return base(u.get_si(), v.get_si(), J);
  size_t k = n / 2;
  Seg s = hg(u >> k, v >> k, J);
  if (!s.n) return s;
  Z x = u, y = v;
  app(s, x, y);
  size_t er = max({bl(s.a), bl(s.b), bl(s.c), bl(s.d), bl(s.e), bl(s.f)}) + 2;
  if (max(bl(x), bl(y)) <= er + 8) return s;
  Seg t = hg(x >> er, y >> er, s.J1);
  return mul(s, t);
}
int main(int c, char **v) {
  int m = atoi(v[1]);
  ll R = atoll(v[2]);
  double T = atof(v[3]);
  Z x, y;
  if (m < 2) {
    for (int J = 0; J < 2; J++) {
      K[J] = 2 + J;
      D[J] = -1;
      KB[J] = 3 + 2 * J;
      DB[J] = -2;
      H[J] = 0;
    }
    x = m ? 1 : 3;
    y = m ? 3 : 0;
  } else {
    K[0] = -3;
    K[1] = 4;
    D[0] = 6;
    D[1] = -1;
    KB[0] = 13;
    KB[1] = 0;
    DB[0] = -5;
    DB[1] = 2;
    H[0] = 5;
    H[1] = -2;
    x = 15;
    y = 37;
  }
  int J = 0;
  ll n = 0, mx = 0, run = 0;
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  double pr = 1000;
  auto one = [&] {
    Z df = x - y - H[J];
    if (df == 0 || df == 1) {
      printf("HALT at round %ld\n", n);
      exit(0);
    }
    Z t;
    if (df < 0) {
      t = 3 * x + K[J];
      y = y - x + D[J];
      x = t;
      run++;
    } else {
      t = 3 * y + KB[J];
      y = x - y + DB[J];
      x = t;
      J ^= 1;
      run = 0;
    }
    mx = max(mx, run);
    n++;
  };
  while (n < 400) one();
  ll lastn = 0;
  while (n < R && el() < T) {
    size_t bb = max(bl(x), bl(y)), want = (R - n) * 4 / 5;
    if (R - n < 60) {
      while (n < R) one();
      break;
    }
    size_t sh = want < bb ? bb - want : 0;
    Seg s = hg(x >> sh, y >> sh, J);
    if (!s.n) {
      one();
      continue;
    }
    if (n + s.n > R) {
      puts("overshoot");
      return 1;
    }
    size_t before = min(bl(x), bl(y)) + 0;
    size_t big = max(bl(x), bl(y));
    app(s, x, y);
    ll rr = max(s.mx, run + s.pre);
    mx = max(mx, rr);
    if (x <= 0 || y < 0 || bl(x) < 2 * rr + 10) {
      printf("CHECK FAILS at %ld\n", n);
      return 1;
    }
    if (big < 2 * rr + 10) {
      printf("size too small for run\n");
      return 1;
    }
    run = s.all ? run + s.n : s.suf;
    n += s.n;
    J = s.J1;
    if (n > pr) {
      printf("rounds %ld bits %zu %zu longest S-run %ld  %.1fs\n", n, bl(x), bl(y), mx, el());
      fflush(stdout);
      pr = n * 2.0;
    }
  }
  Z p = 1000000007;
  Z a = x % p, b = y % p;
  printf("machine %d: rounds %ld J %d bits %zu %zu mod p %s %s longest run %ld  %.1fs no halt\n", m, n, J, bl(x), bl(y),
         a.get_str().c_str(), b.get_str().c_str(), mx, el());
}
