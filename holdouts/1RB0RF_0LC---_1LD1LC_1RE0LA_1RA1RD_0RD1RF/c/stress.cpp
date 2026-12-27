// How special are the tapes of the run? Change them on purpose and see which changed tapes halt (list rules of lean/Runs.lean).
//   g++ -O3 -march=native -fopenmp -o stress stress.cpp && ./stress        (about 5 minutes on 4 cores)
// 1. repeat counts: every repeated word of a real tape (4 or more copies, period up to 24) gets a new random number of copies;
// 2. one side: the left list becomes a random list of 0, odd, 0, odd, .. or the right list a random list of 1s and 2s;
// 3. empty left side: mode C, nothing on the left, random 1s and 2s on the right (the farthest run 1 to 6).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u;
typedef vector<u> V;  // a side, farthest run first, nearest last
struct Tape { V l, r; char q; };
static inline u pop(V &v) { if (v.empty()) return 0; u x = v.back(); v.pop_back(); return x; }

// follow at most T rules; the number of rules before a halt, or -1
long run(Tape &s, long T) {
  V &l = s.l, &r = s.r; char q = s.q;
  for (long i = 0; i < T; i++) switch (q) {
    case 'C': { u n = pop(l);
      if (!n) { u m = pop(l); l.push_back(m + 2); q = 'D'; }
      else if (n == 1) { u m = pop(l), a = pop(r); r.push_back(a + 1); r.push_back(m + 1); }
      else { l.push_back(n - 2); r.push_back(1); }
      break; }
    case 'D': { u p = pop(l), a = pop(r);
      if (!a) { l.push_back(p + 1); q = 'E'; }
      else if (!p) { u k = pop(l); r.push_back(a - 1); r.push_back(k + 1); q = 'C'; }
      else { l.push_back(p - 1); l.push_back(0); l.push_back(0); r.push_back(a - 1); }
      break; }
    case 'E': { u p = pop(l), a = pop(r); l.push_back(p + 1);
      if (!a) q = 'A'; else { r.push_back(a - 1); q = 'D'; }
      break; }
    default: { u p = pop(l), a = pop(r);
      if (a) { l.push_back(p); l.push_back(a - 1); l.push_back(0); q = 'D'; }
      else { if (pop(r)) { s.q = 'H'; return i; } r.push_back(p + 1); q = 'C'; } }
  }
  s.q = q; return -1;
}

V recount(const V &v, mt19937 &g, long &changed) {
  V o; int n = v.size();
  for (int i = 0; i < n;) {
    int per = 0, reps = 0;
    for (int p = 1; p <= 24; p++) {
      int j = i + p; while (j < n && v[j] == v[j - p]) j++;
      int k = (j - i) / p; if (k >= 4 && k * p >= 12 && k * p > per * reps) per = p, reps = k;
    }
    if (!per) { o.push_back(v[i++]); continue; }
    long k = 1 + g() % (2 * reps + 2); changed += k != reps;
    while (k--) o.insert(o.end(), v.begin() + i, v.begin() + i + per);
    i += per * reps;
  }
  return o;
}
V random_left(mt19937 &g, bool top_zero) { V o; int n = 2 * (g() % 100 + 1) + top_zero; for (int i = 0; i < n; i++) o.push_back(i & 1 ? 0 : 1 + 2 * (g() % 5)); if (top_zero == (o.back() != 0)) o.push_back(0); return o; }
V random_right(mt19937 &g, int n) { V o{1 + (u)(g() % 6)}; while ((int)o.size() < n) o.push_back(1 + g() % 2); return o; }

int main() {
  for (auto [from, gap, tapes, draws, T] : {tuple<double, long, int, int, double>{1e5, 10007, 50, 40, 3e6}, {1e7, 1000003, 40, 25, 2e7}}) {
    Tape s{{}, {}, 'A'}; run(s, from); vector<Tape> real; for (int i = 0; i < tapes; i++) run(s, gap), real.push_back(s);
    long h = 0, ch = 0;
    #pragma omp parallel for collapse(2) reduction(+ : h, ch) schedule(dynamic)
    for (int a = 0; a < tapes; a++) for (int j = 0; j < draws; j++) {
      mt19937 g(a * 1000 + j); long c = 0; Tape t{recount(real[a].l, g, c), recount(real[a].r, g, c), real[a].q}; ch += c > 0; h += run(t, T) >= 0; }
    printf("1. new repeat counts, tapes after %.0e rules: %ld of %d halt within %.0e rules (%ld really changed)\n", from, h, tapes * draws, T, ch); fflush(stdout);
  }
  { Tape s{{}, {}, 'A'}; run(s, 1e5); vector<Tape> real; for (int i = 0; i < 300; i++) run(s, 1013), real.push_back(s);
    for (int side = 0; side < 2; side++) { long h = 0, big = 0;
      #pragma omp parallel for collapse(2) reduction(+ : h) reduction(max : big) schedule(dynamic)
      for (int a = 0; a < 300; a++) for (int j = 0; j < 10; j++) {
        mt19937 g(a * 1000 + j); Tape t = real[a]; if (side) t.r = random_right(g, 1 + g() % 200); else t.l = random_left(g, t.l.size() && !t.l.back()); long n = side ? t.r.size() : t.l.size(); if (run(t, 3e5) >= 0) h++, big = max(big, n); }
      printf("2. random %s side: %ld of 3000 halt within 3e5 rules, the longest such side has %ld runs\n", side ? "right" : "left", h, big); fflush(stdout); } }
  for (auto [len, n, T] : {tuple<int, double, double>{12, 1e6, 1e4}, {16, 1e6, 1e4}, {20, 1e6, 1e4}, {24, 1e6, 1e4}, {32, 1e6, 1e4}, {64, 1e6, 1e4}, {2000, 1e4, 3e6}}) {
    long h = 0; string ex;
    #pragma omp parallel for reduction(+ : h) schedule(dynamic, 64)
    for (long i = 0; i < (long)n; i++) {
      mt19937 g(i * 4099 + len); V r = random_right(g, len); Tape t{{}, r, 'C'}; long k = run(t, T);
      if (k >= 0) { h++;
        #pragma omp critical
        if (ex.size() < 60) { ex += "  "; for (int j = len; j--;) ex += to_string(r[j]); ex += " after " + to_string(k); } } }
    printf("3. empty left side, %d random runs on the right: %ld of %.0e halt within %.0e rules%s\n", len, h, n, T, ex.c_str()); fflush(stdout); }
}
