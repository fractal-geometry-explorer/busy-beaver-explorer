// The counter's phases around far entries of the queue, for py/far_halt.py.
//   g++ -O3 -march=native -o far_phases far_phases.cpp && ./far_phases A 272334784 272334741 272320000
//   far_phases START STOP FROM RESET : START = A, C or E; print the phases while entries FROM .. STOP are read
// The trajectory of the epoch map (py/epoch_map.py) is followed as in far_map.cpp: sizes as mantissa and exponent, the level
// exactly.  Here every quantity is also kept modulo 96, so that the parities of the entries pushed far away and the number
// of pairs in a climb modulo 48 are exact.  Output lines, in order:
//   C t u entry level end zeros n1 n3 n7 qs   a climb (x up by twos to the end of the level): parities t, u of the pushed
//                               entries, x = G + (end == 1) after it, times x was 0 on this entry, single pushes so far
//                               with top 1, 3, 7 times the sum, parity of the sum of the queue before the climb
//   1 parity factor entry level               a single push
//   K                                         after this climb the later counter has caught up with the entries in any case
//   U .. [level mod 3, parity of x, gap/F]    an oversized entry (28 s) is pushed; the states possible when it is read
// For K and U the same map is followed a second time, when the pushed entries are read: only its level mod 3, the parity of
// its x and its distance from the entries (a double) are kept, for every state possible at entry RESET.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef __int128 I; typedef long double D; typedef long long ll;
const int M = 96;
static int md(I v) { int r = (int)(v % M); return r < 0 ? r + M : r; }
struct Q { D m; ll e; int r; };                                  // m * 2^e, residue
static Q norm(Q a) { int k; if (a.m == 0) return a; a.m = frexpl(a.m, &k); a.e += k; return a; }
static D val(const Q& a, ll e) { ll d = a.e - e; return d < -200 ? 0 : d > 200 ? 1e60L : ldexpl(a.m, (int)d); }
static Q mk(I v) { return norm(Q{(D)v, 0, md(v)}); }
static Q sub(Q a, I v) { a.r = md((I)a.r - v); if (a.e < 200) a.m -= ldexpl((D)v, -(int)a.e); return norm(a); }
static Q add(const Q& a, const Q& b) { Q t{b.m + val(a, b.e), b.e, (a.r + b.r) % M}; return norm(t); }
I F[180];
static I G(int k) { return F[k] - 2; }

struct Producer {                                                // the first epochs, with x, j and the entries read exact
  std::vector<I> b; size_t p = 0, i = 0; I x; int j; Q s; std::vector<Q> out;
  void push(int a, I c) { Q t{a * s.m + (s.e > 300 ? 0 : ldexpl((D)c, -(int)s.e)), s.e, md((I)a * s.r + c)}; out.push_back(norm(t)); }
  void step() {
    out.clear(); i = 0; I e = b[p], g = G(j);
    if (x > g) { push(1, x); x -= g + 1; j++; }
    else if (x == g) { push(1, x + F[j + 1]); s = add(out[0], s); s = sub(s, e); x = e + x + 2; p++; goto done; }
    else if (x > 0) { push(3, x + g - 2); x += G(j - 1) + 3; j--; }
    else if (e < g) { push(3, -2 * e + g - 2); b[p]++; s = sub(add(out[0], s), -1); x = G(j - 1) + 2; j--; goto done; }
    else { puts("the producer comes to a split"); exit(1); }      // needs entry 41, more than 10^17 pushes away
    s = add(out[0], s);
  done:
    if (b.size() < 100) b.push_back(out[0].e < 120 ? (I)ldexpl(out[0].m, (int)out[0].e) : 0);
  }
  Q next() { while (i >= out.size()) step(); return out[i++]; }
};

int main(int c, char** v) {
  if (c < 5) return puts("far_phases START STOP FROM RESET"), 1;
  F[0] = 3; F[1] = 5; for (int i = 2; i < 180; i++) F[i] = F[i - 1] + F[i - 2];
  char a = v[1][0]; ll stop = atoll(v[2]), from = atoll(v[3]), reset = atoll(v[4]);
  Producer P; std::vector<ll> es; P.x = a == 'A' ? 6 : 5; P.j = a == 'E';
  if (a == 'A') es = {3, 6, 12, 28, 53, 309}; else if (a == 'C') es = {4, 4, 12, 26, 49, 287}; else es = {4, 12, 26, 49};
  I S = 0; for (ll e : es) P.b.push_back(e), P.out.push_back(mk(e)), S += e;
  P.s = mk(S);
  ll lvl = P.j, used = 0, n1 = 0, n3 = 0, n7 = 0, zeros = 0; int sr = md(S);
  Q x = mk(P.x), e = P.next(), f0 = mk(F[lvl]), f1 = mk(F[lvl + 1]), fm = mk(lvl ? F[lvl - 1] : 2);
  auto up = [&]() { fm = f0; f0 = f1; f1 = add(fm, f0); lvl++; };

  struct H { int c; D m; ll e; }; std::vector<H> hs, all;        // 2 (level mod 3) + parity of x; distance in levels m 2^e
  for (int i = 0; i < 6; i++) all.push_back({i, 0, 0});
  const int odd[3] = {1, 1, 0}; const D need = 36 / 0.6942419136306174L;   // levels by which 24 entries grow
  auto rd = [&](int cl, int ep, int& dj) { int j = cl / 2, xp = cl & 1;    // read one entry far below the level
    for (dj = 1;; dj++) { int o = odd[j]; j = (j + 1) % 3; if (xp == o) return 2 * j + (ep ^ 1); ep ^= 1; xp = 1; } };
  auto one = [&](int ep, int f) { (f == 1 ? n1 : f == 3 ? n3 : n7)++; if (used >= from) printf("1 %d %d %lld %lld\n", ep & 1, f, used, lvl);
    int dj; for (auto& h : hs) h.c = rd(h.c, ep & 1, dj); };
  auto climb = [&]() {
    int d = md((I)f0.r - 1 - x.r), m = d / 2, sp = sr & 1, t = (sp + x.r + f0.r) & 1, u = (sp + t + x.r + fm.r + 1) & 1;
    if (used >= from) printf("C %d %d %lld %lld %d %lld %lld %lld %lld %d\n", t, u, used, lvl, d & 1 ? 2 : 1, zeros, n1, n3, n7, sp);
    Q len = norm(Q{f0.m - val(x, f0.e), f0.e, 0}); std::vector<H> nh; bool low = false;
    for (auto h : hs) {
      int cl = h.c, n = 0, dj; for (int i = 0; i < 24; i++) cl = rd(cl, i & 1 ? u : t, dj);
      int c1 = cl; for (int i = 0; i < 24; i++) cl = rd(cl, i & 1 ? u : t, dj), n += dj;
      if (cl != c1) puts("not periodic"), exit(1);
      cl = h.c; for (int i = 0; i < 2 * (m + 48); i++) cl = rd(cl, i & 1 ? u : t, dj);
      D g = val(Q{h.m, h.e, 0}, len.e) + len.m * (n - need) / 24;
      if (g <= 0) low = true;
      else { bool dup = false; for (auto& o : nh) dup |= o.c == cl && o.e == len.e && fabsl(o.m - g) < 1e-9L * g; if (!dup) nh.push_back({cl, g, len.e}); } }
    if (low) { if (nh.empty() && used >= from) puts("K"); nh.insert(nh.end(), all.begin(), all.end()); }
    hs = nh;
    // the sum after the climb: modulo 32 the last three pairs decide, modulo 3 the period is 6
    int gm = md((I)f0.r - 2); auto go = [&](int s, int y, int n, int q) { for (int i = 0; i < n; i++, y += 2) s = (4 * s + y + gm + 94) % q, s = (2 * s + y + fm.r + 1) % q; return s; };
    int a3 = go(sr % 3, x.r, m % 6, 3); sr = go(0, (x.r + 2 * (m + 45)) % 96, 3, 32); while (sr % 3 != a3) sr += 32;
    x = f0; x.r = md((I)f0.r - (d & 1 ? 2 : 1)); };

  for (bool on = false; used < stop;) {
    if (!on && used >= reset) on = true, hs = all;
    for (;;) {
      D d = val(x, f0.e) - f0.m; bool same = fabsl(d) < 1e-15L, top = same && x.r == md((I)f0.r - 1), eq = same && x.r == md((I)f0.r - 2);
      if (eq) {                                                  // the entry is used up; then one step up
        int t = (sr + x.r + f1.r) % M; one(t, 1); sr = md((I)sr + t - e.r); int y = md((I)e.r + 2 + x.r); one(sr + y, 1); sr = md((I)2 * sr + y);
        x = sub(e, -1); up(); used++; zeros = 0; e = P.next(); continue; }
      if (!top && d <= 0) break;
      one(sr + x.r, 1); sr = md((I)2 * sr + x.r);
      if (top) x = Q{0, 0, 0}; else { Q t{x.m - val(f0, x.e), x.e, md((I)x.r - f0.r)}; x = sub(t, -1); }
      up(); if (!top && val(x, 0) >= 0.5L) continue;
      Q f2 = add(f0, f1); D r = val(e, f2.e) / (2 * f2.m); int g = md((I)f0.r - 2), g1 = md((I)fm.r - 2);        // x = 0
      if (val(e, f0.e) < f0.m) { int t = md((I)3 * sr - 2 * e.r + g - 2); one(t, 3); sr = md((I)sr + t + 1); one(sr + fm.r, 1); sr = md((I)2 * sr + fm.r); x = mk(1); }
      else if (r < 0.5L) { int t = sr, w = md((I)6 * sr - 2 * e.r + g1 - 1); one(t, 1); one(w, 3); sr = md((I)sr + t + w + 1); x = mk(1); }
      else if (r < 1) { int t = sr, w = md((I)2 * sr - g - 1), z = md((I)28 * sr - 4 * e.r - 6 * f0.r - 1); one(t, 1); one(w, 1);
        if (used >= from) { printf("U entry %lld level %lld ratio %.4Lf:", used, lvl, r); for (auto& h : hs) printf(" [%d, %d, %.3Lg]", h.c / 2, h.c & 1, val(Q{h.m, h.e, 0}, f0.e) / f0.m); puts(""); }
        one(z, 7); sr = md((I)sr + t + w + z + 1); one(sr + fm.r + 2, 1); sr = md((I)2 * sr + fm.r + 2); x = mk(3); }
      else { printf("HALT at entry %lld, level %lld, ratio %.6Lf\n", used, lvl, r); return 0; }
      zeros++; e = sub(e, -1); }
    climb(); }
  printf("end: entry %lld, level %lld\n", used, lvl); }
