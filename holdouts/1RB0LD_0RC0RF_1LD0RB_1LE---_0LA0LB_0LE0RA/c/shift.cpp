// shift TABLE START_STEP COUNT SECONDS JUMPS [-j FILE N] [-w CLASS:a,b,...,c]...
// The node map of this machine's class certificate only shifts, swaps and resets its counts: every piece has start
// counts s + 2x and target counts t + 2x (checked when TABLE is read; TABLE comes from py/closure/stepcost.py of the
// relative's folder).  So a count is kept as big number + small offset, and a node costs no big arithmetic at all.
// Repeated cycles of pieces are jumped, with the largest number of rounds for which every piece of the cycle still
// applies, and the exact step count is brought up to date at the jumps.  Same run as deep.cpp, about 20 times faster.
//   -j FILE N   write the state (nodes step class counts...) after each of the first N jumps, to compare with deep -j
//   -w ...      a linear form a*n1 + b*n2 + ... + c, watched at the visits of CLASS
// Stops at a halting piece.        g++ -O2 -march=native -o shift shift.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
typedef __int128 I;
// a count: B[b] + d, or just d when b < 0.  Small counts always have b < 0.
struct Num { int b; long d; };
struct Piece { int to, nc, nt; long s[3]; bool free_[3]; long w[3]; long c0; long t[3]; int from[3]; long last = -1000; };
struct Rec { const Piece *p; int cl; long prev; Num c[3]; };
struct Watch { int cl; vector<long> a; long n = 0, atn = 0, ver = -1; Num at[3]; mpz_class best = -1; double rel = 0; };
static const long SMALL = 1L << 60, OFF = 1L << 40;
static vector<vector<Piece>> C;
static mpz_class B[3];
static double lg(const mpz_class &z) { if (z == 0) return 0; long e; double d = mpz_get_d_2exp(&e, z.get_mpz_t()); return log10(fabs(d)) + e * log10(2.0); }
static void addI(mpz_class &z, I v) {
  bool neg = v < 0; unsigned __int128 u = neg ? -(unsigned __int128)v : v; mpz_class h((unsigned long)(u >> 64)); h <<= 64; h += (unsigned long)u;
  if (neg) z -= h; else z += h;
}
int main(int argc, char **v) {
  if (argc < 6) { puts("usage: see the top of shift.cpp"); return 1; }
  ifstream f(v[1]); int K; f >> K; C.resize(K);
  auto die = [](const char *s) { puts(s); exit(3); };
  for (auto &q : C) {
    int nc, np; f >> nc >> np; q.resize(np); if (nc > 3) die("too many counts");
    for (auto &p : q) {
      int nv, nm; f >> p.to >> nv >> p.nt; p.nc = nc; p.c0 = 0; int col[3] = {-1, -1, -1};
      for (int k = 0; k < nc; k++) { f >> p.s[k]; p.free_[k] = false; p.w[k] = 0; for (int u = 0; u < nv; u++) { long a; f >> a; if (a) { if (a != 2 || p.free_[k] || col[u] >= 0) die("not a shift map"); p.free_[k] = true; col[u] = k; } } }
      for (int k = 0; k < p.nt; k++) { f >> p.t[k]; p.from[k] = -1; for (int u = 0; u < nv; u++) { long a; f >> a; if (a) { if (a != 2 || p.from[k] >= 0) die("not a shift map"); p.from[k] = col[u]; } } }
      long six = 1; for (int u = 0; u < nv; u++) six *= 6;
      f >> nm; while (nm--) { int e[3] = {0, 0, 0}, dg = 0, at = 0; for (int u = 0; u < nv; u++) { f >> e[u]; dg += e[u]; if (e[u]) at = u; } long w; f >> w; if (dg > 1 || w % six) die("cost not linear"); if (dg) p.w[col[at]] = w / six; else p.c0 = w / six; }
    }
  }
  if (!f) die("bad table");
  mpz_class step2(v[2]), nodes = 0, big, k, kk, t; step2 *= 2;          // step2: twice the step count
  Num c[3] = {{-1, atol(v[3])}, {-1, 0}, {-1, 0}}; int cl = 0, nc = 1;
  double sec = atof(v[4]); long maxj = atof(v[5]), njf = 0; FILE *jf = nullptr; vector<Watch> W; vector<char> watched(K);
  for (int i = 6; i < argc; i++) {
    if (!strcmp(v[i], "-j")) { jf = fopen(v[i + 1], "w"); njf = atol(v[i + 2]); i += 2; }
    else if (!strcmp(v[i], "-w")) { Watch w; char *q = v[++i]; w.cl = strtol(q, &q, 10); while (*q) w.a.push_back(strtol(q + 1, &q, 10)); watched[w.cl] = 1; W.push_back(w); }
  }
  // steps since the last flush, doubled: acc + sum co[b] * B[b]
  I acc = 0; long co[3] = {0, 0, 0}, pend = 0, ver = 0;
  auto val = [&](const Num &a) { mpz_class z = a.d; if (a.b >= 0) z += B[a.b]; return z; };
  auto flush = [&]() { for (int b = 0; b < 3; b++) if (co[b]) { if (co[b] < 0) die("negative cost"); mpz_addmul_ui(step2.get_mpz_t(), B[b].get_mpz_t(), co[b]); co[b] = 0; } addI(step2, acc); acc = 0; nodes += pend; pend = 0; };
  auto rebase = [&]() {                                                 // new big parts, offsets 0
    mpz_class z[3]; for (int i = 0; i < nc; i++) z[i] = val(c[i]);
    for (int i = 0; i < nc; i++) { if (z[i] < SMALL) c[i] = {-1, z[i].get_si()}; else { B[i].swap(z[i]); c[i] = {i, 0}; } }
    ver++;
  };
  const int H = 256; static Rec h[H]; long hn = 0, h0 = 0, jumps = 0, n = 0; bool halt = false;
  auto t0 = chrono::steady_clock::now(); double el = 0, next = 0;
  auto report = [&](const char *what) {
    flush(); mpz_class st = step2 / 2; size_t d = 0; for (int i = 0; i < nc; i++) { mpz_class z = val(c[i]); d = max(d, mpz_sizeinbase(z.get_mpz_t(), 10)); }
    printf("%s %.0f s: %ld map steps, 10^%.1f nodes, %ld jumps, counts to %zu digits, step count 10^%.2f\n", what, el, n, lg(nodes), jumps, d, lg(st));
    for (auto &w : W) if (w.n) printf("   class %d: %ld values, closest 10^%.1f (jump %ld), closest relative to the counts 10^-%.1f\n", w.cl, w.n, lg(w.best), w.atn, w.rel);
    fflush(stdout);
  };
  while (jumps < maxj) {
    if (!(n & 4095)) { el = chrono::duration<double>(chrono::steady_clock::now() - t0).count(); if (el > sec) break; if (el >= next) { report("at"); next = max(60.0, next * 1.5); } }
    n++;
    if (watched[cl]) for (auto &w : W) if (w.cl == cl) {
      // skip the visit if the form has the value it had last time (the same big parts, offsets on the same level)
      long lev = w.a.back(), old = lev; bool same = w.ver == ver;
      for (int i = 0; i < nc; i++) { lev += w.a[i] * c[i].d; old += w.a[i] * w.at[i].d; same = same && w.at[i].b == c[i].b; }
      if (!same || lev != old) {
        mpz_class s = lev; double L = 0; for (int i = 0; i < nc; i++) { if (c[i].b >= 0) s += w.a[i] * B[c[i].b]; if (w.a[i]) L = max(L, lg(val(c[i]))); }
        s = abs(s); w.n++; if (w.best < 0 || s < w.best) { w.best = s; w.atn = jumps; } w.rel = max(w.rel, L - lg(s));
        w.ver = ver; for (int i = 0; i < nc; i++) w.at[i] = c[i];
      }
    }
    Piece *p = nullptr;
    for (auto &q : C[cl]) {
      bool ok = true;
      for (int i = 0; i < nc && ok; i++) {
        if (c[i].b >= 0) ok = q.free_[i];                               // a big count: above every bound, equal to no constant
        else ok = q.free_[i] ? c[i].d >= q.s[i] && !((c[i].d - q.s[i]) & 1) : c[i].d == q.s[i];
      }
      if (ok) { p = &q; break; }
    }
    if (!p) die("no piece fits");
    acc += 2 * (I)p->c0;
    for (int i = 0; i < nc; i++) if (p->w[i]) { acc += (I)p->w[i] * (c[i].d - p->s[i]); if (c[i].b >= 0) co[c[i].b] += p->w[i]; }
    if (p->to < 0) { halt = true; break; }
    Rec &R = h[hn % H]; R.p = p; R.cl = cl; R.prev = p->last; p->last = hn++; pend++;
    bool wide = false;
    for (int i = 0; i < nc; i++) R.c[i] = c[i];
    for (int i = 0; i < p->nt; i++) { if (p->from[i] < 0) c[i] = {-1, p->t[i]}; else { int j = p->from[i]; c[i] = {R.c[j].b, R.c[j].d - p->s[j] + p->t[i]}; if (c[i].b >= 0 ? labs(c[i].d) > OFF : c[i].d > SMALL) wide = true; } }
    cl = p->to; nc = p->nt;
    if (wide) { flush(); rebase(); h0 = hn; continue; }
    auto at = [&](long b) -> Rec & { return h[(hn - b) % H]; };         // at(1) = the last piece used
    for (long L = hn - 1 - R.prev; L <= 60 && 2 * L <= hn - h0; L = hn - 1 - at(L + 1).prev) {
      if (at(L).cl != cl) continue;
      bool ok = true, moved = false; long d[3];
      for (long i = 1; i <= L && ok; i++) ok = at(i).p == at(i + L).p;
      for (int i = 0; i < nc && ok; i++) {
        Num &x = at(L).c[i], &y = at(2 * L).c[i]; d[i] = c[i].d - x.d;
        ok = c[i].b == x.b && x.b == y.b && x.d - y.d == d[i]; moved = moved || d[i];
      }
      if (!ok || !moved) continue;
      // rounds: the largest k with value - k * fall >= s at every free count of every piece of the last round
      bool some = false; I r0 = 0; long ro[3] = {0, 0, 0}, g = 0;
      struct Low { int b; long fall, m; }; Low low[16]; int nl = 0; bool full = false;
      for (long i = 1; i <= L; i++) {
        const Piece &q = *at(i).p; r0 += 2 * (I)q.c0;
        for (int j = 0; j < q.nc; j++) if (q.free_[j]) {
          Num &x = at(i).c[j]; long dv = x.d - at(i + L).c[j].d;
          if (x.b != at(i + L).c[j].b) die("a cycle that swaps big counts");
          r0 += (I)q.w[j] * (x.d - q.s[j]); if (x.b >= 0) ro[x.b] += q.w[j]; g += q.w[j] * dv;
          if (dv < 0) { int u = 0; while (u < nl && !(low[u].b == x.b && low[u].fall == -dv)) u++; if (u == nl) { if (nl == 16) { full = true; break; } low[nl++] = {x.b, -dv, x.d - q.s[j]}; } else low[u].m = min(low[u].m, x.d - q.s[j]); }
        }
      }
      if (full) break;
      for (int u = 0; u < nl; u++) {
        if (low[u].b < 0) t = low[u].m / low[u].fall;
        else { t = B[low[u].b]; t += low[u].m; mpz_fdiv_q_ui(t.get_mpz_t(), t.get_mpz_t(), low[u].fall); }
        if (!some || t < k) { k = t; some = true; }
      }
      if (!some) { report("a cycle that never ends (the machine does not halt)"); return 0; }
      if (k < 2) break;
      flush();
      t = 0; addI(t, r0); for (int b = 0; b < 3; b++) if (ro[b]) t += ro[b] * B[b];
      step2 += t * k; kk = k * (k + 1) / 2; step2 += g * kk; nodes += k * L;
      {
        mpz_class z[3]; for (int i = 0; i < nc; i++) { z[i] = val(c[i]); z[i] += d[i] * k; }
        for (int i = 0; i < nc; i++) { if (z[i] < SMALL) c[i] = {-1, z[i].get_si()}; else { B[i].swap(z[i]); c[i] = {i, 0}; } }
        ver++;
      }
      jumps++; h0 = hn;
      if (jf && jumps <= njf) { t = step2 / 2; gmp_fprintf(jf, "%Zd %Zd %d", nodes.get_mpz_t(), t.get_mpz_t(), cl); for (int i = 0; i < nc; i++) gmp_fprintf(jf, " %Zd", val(c[i]).get_mpz_t()); fputc('\n', jf); if (jumps == njf) fclose(jf); }
      break;
    }
  }
  el = chrono::duration<double>(chrono::steady_clock::now() - t0).count(); report(halt ? "HALT" : "end");
  if (mpz_odd_p(step2.get_mpz_t())) die("half a step");
  mpz_class M = (mpz_class(1) << 61) - 1; t = step2 / 2 % M; gmp_printf("state: class %d, step mod 2^61-1 = %Zd, counts mod 2^61-1 =", cl, t.get_mpz_t());
  for (int i = 0; i < nc; i++) { t = val(c[i]) % M; gmp_printf(" %Zd", t.get_mpz_t()); } puts("");
  return 0;
}
