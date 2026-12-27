// digit_jump SECONDS LOG10_STEPS [-t FILE N]
// C++ version of ../py/digit_jump.py (read its text first): DeepMind's stack reduction, with every clean stretch of
// digits around the head done in one jump by the digit rule of ../lean/Digits.lean.  Exact step counts (GMP).
//   LOG10_STEPS  stop once the step count is past this power of ten (0: no limit)
//   -t FILE N    write "outer-move steps mode hash" for the first N outer moves, to compare with the Python program
//                (../py/digit_compare.py), where hash is a hash of both stacks
// Stops at a halt.        g++ -O2 -march=native -o digit_jump digit_jump.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
typedef mpz_class Z_;
static const int Z = -1, BUMP = -9;                 // token Z: the cell 0.  A token a >= 0 is 1^(a+1) 0, outward from the head
struct E { int d, g; };                             // a block 1^(d+1) 0^(g+1) of the right stack
enum Mode { FB, CL, DB, DL, BR, HALT };
static const char *NAME[] = {"FB", "CL", "DB", "DL", "BR", "HALT"};
static vector<int> L, U; static vector<E> R = {{0, 0}, {0, 0}, {0, 0}, {1, 0}, {0, 0}}; static Mode m = DB; static Z_ t = 51;
static long leftEnd, rightEnd, made, jumps; static double minratio = 9, minneed = 1e9;
static double lg2(const Z_ &z) { if (z <= 0) return 0; long e; double d = mpz_get_d_2exp(&e, z.get_mpz_t()); return log2(d) + e; }

static void bumpL() { if (L.empty()) L.push_back(0); else L.back()++; }
static void bumpR() { if (R.empty()) R.push_back({0, 0}); else R.back().d++; }
static void two() { R.push_back({0, 0}); R.push_back({0, 0}); }                // push [(0,0),(0,0)]
static void tee() { bumpR(); R.push_back({0, 0}); }                            // push [(0,0),BUMP]

static vector<int> rt, lt, nw, ps, sv;
static long ri; static int eaten; static size_t lj;
static void digitsRight() {                         // digits 0, 1, 2 (= T) right of the head
  rt.clear(); long i = (long)R.size() - 1; eaten = 0;
  while (i >= 0) {
    int d = R[i].d - eaten, g = R[i].g;
    if (d > 0 || g == 1) break;
    if (g == 2) { rt.push_back(1); i--; eaten = 0; }
    else if (i == 0) break;
    else if (R[i - 1].d > 0) { rt.push_back(2); i--; eaten = 1; }
    else if (R[i - 1].g == 0 && !(i >= 2 && R[i - 2].d > 0)) { rt.push_back(0); i -= 2; eaten = 0; }
    else break;
  }
  ri = i;
}
static void digitsLeft() {                          // passed digits left of the head: 0 binary, 1..3 a T in that state
  lt.clear(); size_t j = U.size();
  while (j) {
    int a = U[j - 1];
    if (a == 1) { lt.push_back(2); j--; continue; }
    if (j < 2) break;
    int b = U[j - 2];
    if (a == 0 && b == 0) lt.push_back(0); else if (a == Z && b == 0) lt.push_back(1); else if (a == 0 && b == Z) lt.push_back(3); else break;
    j -= 2;
  }
  lj = j;
}
static bool need(Z_ &n) {                           // need of lean/Digits.lean for everything right of the head
  digitsRight(); if (ri >= 0) return false;
  n = 1; for (size_t k = rt.size(); k--;) if (rt[k] == 2) { n += 2; mpz_fdiv_q_ui(n.get_mpz_t(), n.get_mpz_t(), 3); } else { n *= 2; if (!rt[k]) n -= 1; }
  return true;
}
static void cut() { R.resize(ri + 1); if (eaten) R[ri].d--; }
static void token(int s) { if (s == 0) { U.push_back(0); U.push_back(0); } else if (s == 1) { U.push_back(0); U.push_back(Z); } else if (s == 2) U.push_back(1); else { U.push_back(Z); U.push_back(0); } }
static bool B;                                      // the loop's mode: B (going right) or D
// Steps of a stretch.  Along it the crossing count x goes up by about 3 at each T and down by about 2 at each binary
// digit, and the steps spent at a digit are 19 * |change of x| plus a small constant.  So the sum of |change| is all
// that is needed, and it is added up only where the direction changes.
struct Path {
  Z_ sum; int dir; long rest;
  void start() { sum = 0; dir = 0; rest = 0; }
  void go(int d, const Z_ &x) {                     // the next change of x has sign d (0: the end)
    if (d == dir) return;
    if (dir) { if (dir > 0) sum += x; else sum -= x; }
    if (d) { if (d > 0) sum -= x; else sum += x; }
    dir = d;
  }
  void add() { mpz_addmul_ui(t.get_mpz_t(), sum.get_mpz_t(), 19); t += rest; }
};
static bool jump() {
  static const int S[4] = {0, 0, 3, 18};            // steps a T has used since it was at rest
  static Z_ x, o; static Path w; long f;
  digitsRight(); if (rt.empty()) return false;
  digitsLeft(); jumps++;
  auto X = x.get_mpz_t(), O = o.get_mpz_t();
  size_t nl = lt.size(), n = nl + rt.size(); sv.assign(n, 2);
  x = 0; w.start();
  for (size_t k = 0; k < n; k++) {                  // arrivals from the left if the head leaves at the left
    if (k == nl) { w.go(0, x); x += 1; }
    int s = k < nl ? lt[nl - 1 - k] : -1, y = k < nl ? (s ? 2 : 1) : rt[k - nl];
    if (y == 2) { w.go(1, x); mpz_mul_ui(X, X, 3); if (s > 0) { if (s < 3) mpz_add_ui(X, X, 3 - s); w.rest += 31 - S[s] - 19 * (3 - s); } }
    else {
      w.go(-1, x); int odd = mpz_odd_p(X) != 0, r = odd ^ (1 - y); sv[k] = y ^ odd;
      if (!y) mpz_add_ui(X, X, 1);
      mpz_fdiv_q_2exp(X, X, 1); w.rest += 12 * (1 - y - r) + (s == 0 ? 4 : 0);
    }
  }
  w.go(0, x);
  if (x == 0) {                                     // the head leaves at the left
    w.add(); cut();
    for (size_t k = n; k--;) if (sv[k] == 2) tee(); else if (sv[k]) R.push_back({0, 2}); else two();
    U.resize(lj); B = false; return true;
  }
  o = 1; nw.clear(); w.start();                     // the head gets through on the right: passes needed, right to left
  for (size_t k = rt.size(); k--;) {
    int y = rt[k], s = 0;
    if (y == 2) { w.go(-1, o); mpz_add_ui(O, O, 2); f = mpz_fdiv_q_ui(O, O, 3); s = f + 1; w.rest += 26 + S[s] - 19 * s; }
    else { w.go(1, o); mpz_mul_2exp(O, O, 1); if (!y) mpz_sub_ui(O, O, 1); w.rest += 12 * (1 - y) - 4; }
    nw.push_back(s);
  }
  w.go(0, o); o -= 1; ps.clear();
  for (int s : lt) {
    if (s == 0) { w.go(1, o); mpz_mul_2exp(O, O, 1); ps.push_back(0); }
    else { w.go(-1, o); if (s > 1) mpz_add_ui(O, O, s - 1); f = mpz_fdiv_q_ui(O, O, 3); int k = f + 1; w.rest += S[k] - S[s] - 19 * (k - s); ps.push_back(k); }
  }
  w.go(0, o); w.add();
  if (o != 0) { puts("passes left over"); exit(3); }
  cut(); U.resize(lj);
  for (size_t k = ps.size(); k--;) token(ps[k]);
  for (size_t k = nw.size(); k--;) token(nw[k]);
  return true;
}
static void bumpU() { if (U.back() == Z) U.back() = 0; else U.back()++; }
static void loop() {
  static Z_ nd; U.assign(1, Z); B = true;
  for (;;) {
    bool ex = false, halt = false;
    if (B) {
      if (!R.empty() && jump()) {}
      else if (R.empty()) {
        rightEnd++; int a = U.back(); U.pop_back(); if (a == Z) U.push_back(a);
        if (a > 1) { halt = true; t += 4; }
        else { if (a == 1) { R.push_back({0, 0}); R.push_back({1, 0}); R.push_back({0, 0}); } else two(); B = false; t += a == Z ? 15 : a == 0 ? 3 : 32; }
      } else {
        E e = R.back(); R.pop_back();
        if (e.d) { R.push_back({e.d - 1, e.g}); U.push_back(Z); t += 3; }
        else if (e.g == 0) { U.push_back(0); t += 4; }
        else { if (e.g == 1) tee(); else two(); B = false; t += 7; }
      }
    } else {
      size_t n = U.size();
      if (n > 1 && U[n - 1] == Z && U[n - 2] == 1) {
        made++; if (need(nd)) { double a = lg2(nd), b = lg2(t); if (b > 30) { minratio = min(minratio, a / b); } minneed = min(minneed, a); }
      }
      int a = U.back(); U.pop_back();
      if (a == Z) { if (U.empty()) { ex = true; t += 2; } else { bumpU(); B = true; t += 3; } }
      else if (a == 0) {
        if (U.empty()) { puts("empty token list"); exit(3); }
        int b = U.back(); U.pop_back();
        if (b == Z) { tee(); t += 13; }
        else if (b == 0) { R.push_back({0, 2}); t += 4; }
        else if (b > 1) { halt = true; t += 5; }
        else { two(); if (U.empty()) { ex = true; t += 18; } else { bumpU(); B = true; t += 19; } }
      }
      else if (a == 1) { U.push_back(Z); U.push_back(0); B = true; t += 15; }
      else if (a == 2) { two(); t += 6; }
      else if (a == 3) { U.push_back(Z); U.push_back(0); U.push_back(0); B = true; t += 19; }
      else { halt = true; t += 7; }
    }
    if (halt) { m = HALT; return; }
    if (ex) { bumpL(); m = FB; return; }
    bool anyZ = false; for (size_t k = U.size(); k-- && !anyZ;) anyZ = U[k] == Z;
    if (!anyZ) { L.insert(L.end(), U.begin(), U.end()); m = B ? BR : DB; return; }
  }
}
static void step() {
  if (L.empty() || (m == DB && L.size() == 1 && L[0] == 0)) leftEnd += m != DB || !L.empty();
  switch (m) {
    case FB: m = BR; t += 1; break;
    case CL:
      if (L.empty()) { L.push_back(0); bumpR(); t += 3; }
      else if (L.back() == 0) { L.pop_back(); t += 1; loop(); }
      else { L.back()--; m = BR; t += 1; }
      break;
    case DB: {
      if (L.empty()) { L.push_back(0); m = FB; t += 2; break; }
      int a = L.back(); L.pop_back();
      if (a == 0 && L.empty()) { L.push_back(0); R.push_back({0, 1}); m = CL; t += 5; }
      else if (a == 0) { int b = L.back(); L.pop_back(); R.push_back({0, 2}); t += 4; if (b) { L.push_back(b - 1); m = DL; } }
      else if (a == 1) { bumpL(); R.push_back({1, 0}); m = CL; t += 7; }
      else { two(); t += 6; if (a > 2) { L.push_back(a - 3); m = DL; } }
      break; }
    case DL:
      if (L.empty()) { L.push_back(0); m = FB; t += 2; }
      else if (L.back() == 0) { L.pop_back(); bumpR(); m = FB; t += 1; }
      else m = HALT;
      break;
    default:
      if (R.empty()) {
        if (L.empty()) { L.push_back(0); R.push_back({1, 0}); m = CL; t += 4; break; }
        int a = L.back(); L.pop_back(); two(); t += 3; m = DB; if (a) { L.push_back(a - 1); m = DL; }
      } else {
        E e = R.back(); R.pop_back();
        if (e.d) { R.push_back({e.d - 1, e.g}); t += 3; loop(); }
        else if (e.g == 0) { L.push_back(0); m = FB; t += 3; }
        else { if (e.g == 1) tee(); else two(); m = DB; t += 7; }
      }
  }
}
static unsigned long hashAll() {
  unsigned long h = 1469598103UL; const unsigned long P = 2147483647UL;
  for (int a : L) h = (h * 131 + a + 1) % P;
  h = (h * 131 + 77) % P;
  for (auto &e : R) h = (h * 131 + 4 * e.d + e.g + 1) % P;
  return h;
}
int main(int c, char **v) {
  if (c < 3) { puts("usage: digit_jump SECONDS LOG10_STEPS [-t FILE N]"); return 1; }
  double sec = atof(v[1]), stop = atof(v[2]), next = 0, el = 0; FILE *f = nullptr; long N = 0, n = 0, dl = 0;
  if (c > 5) { f = fopen(v[4], "w"); N = atol(v[5]); }
  auto t0 = chrono::steady_clock::now();
  auto rep = [&](const char *w) {
    long cells = 0; for (int a : L) cells += a + 2; for (auto &e : R) cells += e.d + e.g + 2;
    printf("%s %.0f s: %ld outer moves, mode %s, 10^%.2f steps, %ld cells, %ld jumps; left end %ld, right end %ld; 0111 made %ld times, need >= 2^%.0f, >= t^%.2f after 10^9 steps; mode DL %ld\n",
           w, el, n, NAME[m], lg2(t) * log10(2.0), cells, jumps, leftEnd, rightEnd, made, minneed, minratio, dl); fflush(stdout);
  };
  while (m != HALT) {
    if (n < N) { gmp_fprintf(f, "%ld %Zd %s %lu\n", n, t.get_mpz_t(), NAME[m], hashAll()); if (n + 1 == N) fclose(f); }
    if (!(n & 1023)) { el = chrono::duration<double>(chrono::steady_clock::now() - t0).count(); if (el > sec || (stop && lg2(t) * log10(2.0) > stop)) break; if (el >= next) { rep("at"); next = max(20.0, next * 1.6); } }
    step(); n++; dl += m == DL;
  }
  rep(m == HALT ? "HALT" : "end"); Z_ M = (Z_(1) << 61) - 1, r = t % M; gmp_printf("state after %ld outer moves: steps mod 2^61-1 = %Zd, stacks %lu\n", n, r.get_mpz_t(), hashAll());
  return 0;
}
