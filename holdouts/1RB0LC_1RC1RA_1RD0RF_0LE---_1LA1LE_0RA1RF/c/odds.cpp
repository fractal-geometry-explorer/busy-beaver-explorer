// How likely is a halt for this table?  Two experiments with its list rules (lean/Runs.lean in the folder of
// 1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF; the same table).
//   g++ -O3 -march=native -fopenmp -o odds odds.cpp
//   ./odds starts 4000000 1.5e4 8     random starting tapes (up to 8 runs a side, all four modes): at which age do they halt?  1 min
//   ./odds changes D                  change a few neighbouring runs on tapes of the run from blank tape (mode D is this machine)  4 min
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

void starts(int n, double T, int len) {
  map<int, long> hist; long alive = 0;
  #pragma omp parallel for schedule(dynamic) reduction(+ : alive)
  for (int t = 0; t < n; t++) {
    mt19937 g(t * 7919u + 11); Tape s; s.q = "ACDE"[g() % 4]; int a = g() % (len + 1), b = g() % (len + 1);
    for (int i = 0; i < a; i++) s.l.push_back(g() % 4);
    for (int i = 0; i < b; i++) s.r.push_back(1 + g() % 3);
    long h = run(s, (long)T);
    if (h < 0) alive++; else {
      #pragma omp critical
      hist[(int)floor(2 * log10(h + 1.0))]++; }
  }
  long at = n;
  printf("%d tapes, up to %d runs a side, followed for %.1e rules: %ld do not halt\n", n, len, T, alive);
  for (auto &x : hist) {
    printf("  rules 10^%.1f to 10^%.1f: %ld of the %ld still running halt (%.1e)\n", x.first / 2., x.first / 2. + .5, x.second, at, (double)x.second / at);
    at -= x.second;
  }
}

void changes(char q0) {
  for (double age : {1e3, 1e5, 1e7}) {
    Tape s{{}, {}, q0}; run(s, (long)age); vector<Tape> real; size_t len = 0;
    for (int i = 0; i < 200; i++) run(s, (long)(age / 97) + 13), real.push_back(s), len += s.l.size() + s.r.size();
    double T = min(3e6, age * 20 + 2e5); int draws = T > 1e6 ? 5 : 20;
    for (int w : {1, 2, 4, 8}) {
      long H = 0, n = 0;
      #pragma omp parallel for reduction(+ : H, n) schedule(dynamic)
      for (int a = 0; a < 200; a++) for (int j = 0; j < draws; j++) {
        mt19937 g(a * 1000003u + j * 7919u + w * 31u); Tape t = real[a]; size_t N = t.l.size() + t.r.size();
        if (N < (size_t)w + 2) continue;
        size_t p = g() % (N - w);  // left side far to near, then right side near to far
        for (int k = 0; k < w; k++) {
          size_t i = p + k; bool left = i < t.l.size(); u &x = left ? t.l[i] : t.r[t.r.size() - 1 - (i - t.l.size())];
          x = left && g() % 2 ? 0 : 1 + g() % 3;
        }
        n++; if (run(t, (long)T) >= 0) H++;
      }
      printf("age %.0e rules, about %zu runs on the tape, %d neighbouring runs changed: %ld of %ld halt within %.1e rules\n", age, len / 200, w, H, n, T);
      fflush(stdout);
    }
  }
}

int main(int c, char **v) {
  string m = c > 1 ? v[1] : "";
  if (m == "starts" && c > 4) starts(atoi(v[2]), atof(v[3]), atoi(v[4]));
  else if (m == "changes" && c > 2) changes(*v[2]);
  else { puts("usage: odds starts N RULES RUNS | odds changes A|C|D|E"); return 1; }
}
