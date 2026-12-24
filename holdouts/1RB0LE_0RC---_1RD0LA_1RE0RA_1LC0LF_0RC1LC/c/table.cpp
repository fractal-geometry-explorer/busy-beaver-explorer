// The rule table of py/rules.py as a stand-alone simulator of 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC.
// The wall is kept as L (up to the place looked at) and R (right of it), so a bounce costs only the
// distance to the next break.  Bounces without a rule are printed and done on the machine itself.
//   g++ -O2 -o table table.cpp && ./table BOUNCES [CHECK_EVERY [flips]]
// With CHECK_EVERY (0: never) every such bounce is also compared with the machine on the whole tape.
// With `flips` the part of the wall left of the marker is printed whenever it is flipped (for py/front.py).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <string>
#include <vector>
extern "C" {
#include "bounce.c"
}
using namespace std;
typedef int T;
const T MARK = 1000000000;
typedef vector<T> Vec;
Vec L;
deque<T> R;
bool val(T x) { return x >= 1 && x < MARK; }
void push(initializer_list<T> a) { for (T x : a) L.push_back(x); }
void zeros(long n) { L.insert(L.end(), n, 0); }
void F(T v) { L.push_back(1); zeros(2L * v - 1); }                       // 1 0 (0 0)^(v-1)
void back(size_t keep) { while (R.size() > keep) { L.push_back(R.front()); R.pop_front(); } }
// move regular tokens from L to R; true if a break is found (L.back()), vp says whether it is a value place
bool scan(bool &vp) {
  while (!L.empty()) {
    T x = L.back();
    if (vp ? !val(x) : x != 0) return true;
    R.push_front(x); L.pop_back(); vp = !vp;
  }
  return false;
}
T add(T a, T c) { return a >= 0 ? a + c : a - 4 * c; }
// merge, shift, push, marker step at the break L.back(); the token after it is R.front()
const char *local(bool vp) {
  T v = L.back(); size_t n = L.size();
  if (vp) {
    if (v != 0 || R.size() < 2 || !val(R[1])) return nullptr;
    T c = R[1]; R.pop_front(); R.pop_front(); L.pop_back();
    if (n == 1) L.push_back(-4 * c); else L.back() = add(L.back(), c);
    return "merge";
  }
  if (R.empty()) return nullptr;
  T c = R[0];
  if (val(v) && n >= 2 && L[n - 2] == 0 && val(c)) {
    R.pop_front(); L.pop_back(); L.pop_back();
    if (L.empty()) L.push_back(-4); else L.back() = add(L.back(), 1);
    zeros(2L * v - 1); L.push_back(c - 1);
    return "shift";
  }
  if (val(v) && n >= 2 && val(L[n - 2]) && val(c)) {
    R.pop_front(); L.pop_back();
    R.push_front(c - 1); for (long k = 0; k < 2L * v - 1; k++) R.push_front(0);
    R.push_front(1); R.push_front(0);
    bool p = true;
    if (!scan(p)) return nullptr;
    return local(p);
  }
  if (v >= MARK && n >= 2 && L[n - 2] >= 0 && L[n - 2] < MARK && val(c)) {
    R.pop_front(); T x = L[n - 2]; L.pop_back(); L.back() = MARK + x;
    zeros(2L * (v - MARK)); L.push_back(c - 1);
    return "marker step";
  }
  return nullptr;
}
bool regularLeft(size_t n, bool lastMayBeZero) {                          // L[0..n) regular and beginning with 0
  if (n % 2 || n == 0) return false;
  bool vp = true;
  for (size_t i = n; i-- > 0; vp = !vp) {
    T x = L[i];
    if (vp ? !(val(x) || (lastMayBeZero && i == n - 1 && x == 0)) : x != 0) return false;
  }
  return true;
}
void flipTail(const Vec &V, size_t from) { for (size_t i = from; i < V.size(); i++) F(V[i]); L.push_back(MARK); }
// one bounce; returns the rule name, or nullptr (then the state is spoilt and the caller restores it)
const char *step() {
  bool vp = R.size() % 2 == 0;
  if (!scan(vp)) {
    if (R.size() % 2 || R.empty()) return nullptr;
    Vec V; for (size_t i = 1; i < R.size(); i += 2) V.push_back(R[i]);
    R.clear(); L.push_back(0); flipTail(V, 0); return "flip";
  }
  size_t n = L.size(); T v = L.back();
  if (R.empty()) {
    if (v == 0 && n >= 2 && L[n - 2] == 0) { L.pop_back(); L.back() = 1; return "end step"; }
    if (v == MARK && n >= 3 && L[n - 2] == 0 && val(L[n - 3])) {
      L.pop_back(); L.pop_back(); L.back()++;
      bool p = true;
      if (!scan(p) || !local(p)) return nullptr;
      back(0); push({0, 1, 0, 0}); return "turn";
    }
    return nullptr;
  }
  if (n == 1 && v < 0 && v % 4 == 0 && (vp || v == -4)) {
    Vec V; for (size_t i = vp ? 1 : 0; i < R.size(); i += 2) V.push_back(R[i]);
    R.clear(); L.clear();
    if (vp) { zeros(-v / 2 + 1); flipTail(V, 0); }
    else { push({0, 0, 0, MARK + 1, 0}); zeros(2L * (V[0] - 1)); flipTail(V, 1); }
    return "flip";
  }
  if (!vp || v < MARK) {
    size_t before = R.size();
    const char *r = local(vp);
    if (!r) return nullptr;
    if (R.size() > before) back(before % 2 ? 1 : 0);                      // after a push: look again from the right
    R.push_back(0); R.push_back(1); return r;
  }
  // marker on a value place, R = 0 v1 0 v2 ... regular
  T S = v - MARK; L.pop_back(); n--;
  auto takeV = [&]() { Vec V; for (size_t i = 1; i < R.size(); i += 2) V.push_back(R[i]); R.clear(); return V; };
  if (n % 2 && n >= 1 && L[n - 1] == 0 && (n == 1 || regularLeft(n - 1, true) )) {
    if (n > 1 || true) {
      Vec H(L.begin(), L.end()), V = takeV();
      L.clear(); L.push_back(0);
      bool cancel = n > 1 && H[n - 2] == 0;
      for (size_t i = 1; i + 1 < n; i += 2) if (H[i]) F(H[i]);
      if (cancel) push({1, 0}); else if (n > 1) zeros(2);
      if (n > 1) {
        if (S >= 1) { push({MARK, 0}); zeros(2L * (S - 1)); flipTail(V, 0); }
        else { L.push_back(MARK + 1); zeros(2L * V[0] - 1); flipTail(V, 1); }
        return "flip";
      }
      return nullptr;
    }
  }
  deque<T> Q;
  if (n == 0 || val(L[n - 1])) {
    bool reg = n == 0 || regularLeft(n, false), ones = true;
    if (reg) {
      Vec H(L.begin(), L.end()); L.clear(); L.push_back(0);
      for (size_t i = 1; i < n; i += 2) { if (H[i] != 1) ones = false; F(H[i]); }
      T V = R[1];
      if (S == 0) { R.pop_front(); R.pop_front(); L.push_back(-4 * V); R.push_back(0); R.push_back(1); return "left bounce"; }
      if (ones) {
        if (S == 1) { R.pop_front(); R.pop_front(); push({0, 0, MARK + V}); }
        else push({0, MARK, S - 2});
        R.push_back(0); R.push_back(1); return "left bounce";
      }
      if (L[L.size() - 2] != 0) return nullptr;
    } else {
      Q.swap(R); bool p = true;
      if (!scan(p) || !local(p)) return nullptr;
      back(0); zeros(3); R.swap(Q);
    }
    n = L.size();
  }
  if (n < 2 || L[n - 1] != 0 || L[n - 2] < 0 || L[n - 2] >= MARK) return nullptr;
  L.pop_back(); L.back() += 2;
  if (S == 0) {
    R.push_back(0); R.push_back(1);
    size_t keep;
    if (R[1] == 1) { T w = R[3]; for (int k = 0; k < 4; k++) R.pop_front(); keep = R.size(); R.push_front(MARK + w); for (int k = 0; k < 3; k++) R.push_front(0); }
    else { T w = R[1]; R.pop_front(); R.pop_front(); keep = R.size(); R.push_front(w - 2); R.push_front(MARK); R.push_front(0); R.push_front(0); }
    Q.swap(R); bool p = true;
    if (!scan(p) || !local(p)) return nullptr;
    back(0); R.swap(Q); back(keep); return "left bounce";
  }
  Vec V = takeV(); bool p = true;
  if (!scan(p) || !local(p)) return nullptr;
  back(0); zeros(3);
  if (S >= 2) { push({MARK, 0}); zeros(2L * (S - 2)); flipTail(V, 0); }
  else { L.push_back(MARK + 1); zeros(2L * V[0] - 1); flipTail(V, 1); }
  return "left bounce, flip";
}
Vec word() { Vec w(L); w.insert(w.end(), R.begin(), R.end()); return w; }
long mcells;
Vec machine(const Vec &w, long &steps) {
  const long PAD = 4096; vector<uint8_t> t(PAD, 0);
  for (T x : w) { long b = x < 0 ? -(long)x : x >= MARK ? 4L * (x - MARK) + 2 : 4L * x + 1; t.insert(t.end(), b, 1); t.push_back(0); }
  t.push_back(1); t.push_back(1); long pos = t.size(); t.resize(pos + 8, 0); long out[3];
  if (bounce(t.data(), t.size(), pos, 1L << 62, out)) { printf("MACHINE DID NOT RETURN\n"); exit(2); }
  steps = out[0]; mcells = pos - PAD;
  long a = 0, e = out[2]; while (!t[a]) a++; while (!t[e - 1]) e--;
  Vec r; for (long i = a; i < e;) { long j = i; while (j < e && t[j]) j++;
    long b = j - i; if (j < e && !t[j + 1]) { printf("TWO ZEROS\n"); exit(3); }
    r.push_back(b % 4 == 1 ? b / 4 : b % 4 == 2 ? MARK + b / 4 : (T)-b); i = j + 1; }
  if (r.back() != MARK) { printf("END IS NOT 11\n"); exit(4); }
  r.pop_back(); return r;
}
string show(const Vec &w, size_t from, size_t to) {
  string s; for (size_t i = from; i < to && i < w.size(); i++) { T x = w[i];
    s += x >= MARK ? "<" + to_string(x - MARK) + "> " : x < 0 ? "[" + to_string(-x) + "] " : to_string(x) + " "; }
  return s;
}
int main(int argc, char **argv) {
  long N = atof(argv[1]), every = argc > 2 ? atol(argv[2]) : 0, checked = 0, norule = 0;
  const char *names[] = {"merge", "shift", "marker step", "end step", "turn", "flip", "left bounce", "left bounce, flip"}; long cnt[8] = {0};
  L = {0}; long nextrep = 1, most = 0;                                    // most: irregular blocks after a flip, from bounce 400 on
  for (long n = 1; n <= N; n++) {
    bool chk = every && n % every == 0, danger;
    Vec save; Vec truth; long st;
    // a copy is kept only when a rule may fail: anything but the cheap local cases
    bool vp = R.size() % 2 == 0;
    bool br = scan(vp);
    danger = !br || (vp && L.back() >= MARK) || L.size() < 3 || (!vp && L[L.size() - 2] != 0) || n < 400;
    if (chk || danger) save = word();
    if (chk) { truth = machine(save, st); checked++; }
    size_t brk = L.size();
    Vec H; if (argc > 3 && br && vp && !R.empty() && L.back() >= MARK) H = L;
    const char *r = step();
    if (!H.empty() && r && string(r) == "flip") printf("flip %ld: %s\n", n, show(H, 0, H.size()).c_str());
    if (!r) {
      norule++;
      if (save.empty()) { printf("no rule at bounce %ld without a copy\n", n); return 5; }
      truth = machine(save, st); L = truth; R.clear();
      printf("no rule: bounce %ld, %zu blocks, break at %zu: %s=> %s\n", n, save.size(), brk,
             show(save, brk > 9 ? brk - 9 : 0, brk + 6).c_str(), show(truth, brk > 9 ? brk - 9 : 0, brk + 8).c_str()); fflush(stdout);
    } else {
      for (int k = 0; k < 8; k++) if (r == string(names[k])) cnt[k]++;
      if (chk && word() != truth) { printf("WRONG at bounce %ld (%s)\n", n, r); return 1; }
    }
    if (r && n >= 400 && string(r).find("flip") != string::npos) {
      long k = 0; for (size_t i = 0; i + 1 < L.size(); i++) k += L[i] < 0 || L[i] >= MARK;
      if (k > most) { most = k; printf("bounce %ld: %ld irregular block(s) besides the end\n", n, k); }
    }
    if (n == nextrep || n == N) {
      Vec w = word(); uint64_t h = 1469598103934665603ULL; for (T x : w) h = (h ^ (uint32_t)(x >= MARK ? x - MARK + 1000000 : x)) * 1099511628211ULL;
      size_t f = 0; if (w[0] == 0) while (2 * f + 2 < w.size() && w[2 * f + 1] == 1 && w[2 * f + 2] == 0) f++;
      printf("bounce %ld: %zu blocks, hash %016lx, front %zu pairs, no rule %ld, compared %ld\n", n, w.size(), h, f, norule, checked); fflush(stdout);
      if (n == nextrep) nextrep *= 2;
    }
  }
  for (int k = 0; k < 8; k++) printf("%12ld  %s\n", cnt[k], names[k]);
}
