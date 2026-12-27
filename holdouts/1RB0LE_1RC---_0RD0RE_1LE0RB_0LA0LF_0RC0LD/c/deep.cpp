// deep TABLE START_STEP COUNT SECONDS NODES [-t FILE N] [-j FILE N] [-w CLASS:a,b,...,c]...
// Runs the node map of a class certificate with exact big integers and exact step counts, from class 0 with count
// COUNT at step START_STEP.  TABLE comes from py/closure/stepcost.py.
// When the last p pieces repeat the p before them and the counts moved by the same vector both times, the cycle is
// jumped: inside a cycle every variable x of every piece is affine in the round, so the cycle repeats as long as all
// of them stay >= 0.  The largest such number of rounds is taken at once and the steps are summed exactly.
//   -t FILE N   write the first N nodes (step class counts...), without jumps
//   -j FILE N   write the state (nodes step class counts...) after each of the first N jumps
//   -w ...      a linear form a*n1 + b*n2 + ... + c, watched at the visits of CLASS (at both ends of a jump)
// Stops at a halting piece.        g++ -O2 -march=native -o deep deep.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef vector<mpz_class> Vec;
struct Mono { int e[3]; long w; };
struct Piece { int to, nv; vector<vector<long>> s, t; vector<Mono> cost; int id; long last = -1000; };
struct Class { int nc; vector<Piece> p; vector<int> order; };
static vector<Class> C;
static mpz_class r;

static bool solve(const Piece &p, const Vec &c, Vec &x) {
  int nc = c.size(); unsigned known = 0, all = (1u << p.nv) - 1, done = 0;
  for (int k = 0; k < nc; k++) {                       // fixed counts first: the cheap test
    bool f = true; for (int v = 0; v < p.nv; v++) if (p.s[k][v + 1]) f = false;
    if (f) { if (c[k] != p.s[k][0]) return false; done |= 1u << k; }
  }
  for (bool ch = true; ch;) {
    ch = false;
    for (int k = 0; k < nc; k++) if (!(done >> k & 1)) {
      int u = -1, n = 0;
      for (int v = 0; v < p.nv; v++) if (p.s[k][v + 1] && !(known >> v & 1)) { u = v; n++; }
      if (n > 1) continue;
      r = c[k]; r -= p.s[k][0];
      for (int v = 0; v < p.nv; v++) if (v != u && p.s[k][v + 1]) { if (p.s[k][v + 1] > 0) mpz_submul_ui(r.get_mpz_t(), x[v].get_mpz_t(), p.s[k][v + 1]); else return false; }
      done |= 1u << k; ch = true;
      if (n == 0) { if (r != 0) return false; continue; }
      if (r < 0 || mpz_fdiv_q_ui(x[u].get_mpz_t(), r.get_mpz_t(), p.s[k][u + 1])) return false;
      known |= 1u << u;
    }
  }
  if (known != all || done != (1u << nc) - 1) { fprintf(stderr, "piece not triangular\n"); exit(3); }
  return true;
}
static void cost(const Piece &p, const Vec &x, mpz_class &out) {
  static mpz_class m; mpz_class s = 0; long six = 1; for (int i = 0; i < p.nv; i++) six *= 6;
  for (auto &q : p.cost) { m = q.w; for (int v = 0; v < p.nv; v++) for (int i = 0; i < q.e[v]; i++) m *= x[v]; s += m; }
  if (!mpz_divisible_ui_p(s.get_mpz_t(), six)) { fprintf(stderr, "cost not integral\n"); exit(3); }
  mpz_divexact_ui(out.get_mpz_t(), s.get_mpz_t(), six);
}
static double lg(const mpz_class &z) { if (z == 0) return -1; long e; double d = mpz_get_d_2exp(&e, z.get_mpz_t()); return log10(fabs(d)) + e * log10(2.0); }

struct Watch { int cl; vector<long> a; long n = 0, neg = 0; bool any = false; mpz_class best; double rel = 0; long atn = 0; };
struct Rec { int cl; const Piece *p; long prev; Vec x, c; };      // prev: when p was used before
int main(int argc, char **v) {
  if (argc < 6) { puts("usage: see the top of deep.cpp"); return 1; }
  ifstream f(v[1]); int K; f >> K; C.resize(K);
  for (auto &q : C) {
    int np; f >> q.nc >> np; q.p.resize(np);
    for (int i = 0; i < np; i++) {
      Piece &p = q.p[i]; int nt, nm; f >> p.to >> p.nv >> nt; p.id = i; q.order.push_back(i);
      p.s.assign(q.nc, vector<long>(p.nv + 1)); p.t.assign(nt, vector<long>(p.nv + 1));
      for (auto &a : p.s) for (auto &b : a) f >> b;
      for (auto &a : p.t) for (auto &b : a) f >> b;
      f >> nm; p.cost.resize(nm);
      for (auto &m : p.cost) { m.e[0] = m.e[1] = m.e[2] = 0; for (int i = 0; i < p.nv; i++) f >> m.e[i]; f >> m.w; }
    }
  }
  if (!f) { puts("bad table"); return 1; }
  mpz_class step(v[2]); Vec c(1); c[0] = mpz_class(v[3]); double sec = atof(v[4]); long maxn = atof(v[5]);
  FILE *tr = nullptr, *jf = nullptr; long ntr = 0, njf = 0; vector<Watch> W;
  for (int i = 6; i < argc; i++) {
    if (!strcmp(v[i], "-t")) { tr = fopen(v[i + 1], "w"); ntr = atol(v[i + 2]); i += 2; }
    else if (!strcmp(v[i], "-j")) { jf = fopen(v[i + 1], "w"); njf = atol(v[i + 2]); i += 2; }
    else if (!strcmp(v[i], "-w")) { Watch w; char *q = v[++i]; w.cl = strtol(q, &q, 10); while (*q) w.a.push_back(strtol(q + 1, &q, 10)); W.push_back(w); }
  }
  const int H = 256; vector<Rec> h(H); long n = 0, hn = 0, h0 = 0, jumps = 0; mpz_class nodes = 0; int cl = 0; mpz_class g, t1, t2;
  auto t0 = chrono::steady_clock::now(); double next = 0, el = 0;
  auto look = [&](int cc, const Vec &cs) {
    for (auto &w : W) if (w.cl == cc) {
      mpz_class s = w.a.back(); for (size_t i = 0; i < cs.size(); i++) s += w.a[i] * cs[i];
      double L = 0; for (size_t i = 0; i < cs.size(); i++) if (w.a[i]) L = max(L, lg(cs[i]));
      if (s < 0) w.neg++;
      s = abs(s); w.n++;
      if (!w.any || s < w.best) { w.best = s; w.any = true; w.atn = n; }
      w.rel = max(w.rel, L - lg(s));
    }
  };
  auto report = [&](const char *what) {
    size_t d = 0; for (auto &z : c) d = max(d, mpz_sizeinbase(z.get_mpz_t(), 10));
    printf("%s %.0f s: %ld map steps, 10^%.1f nodes, %ld jumps, counts to %zu digits, step count 10^%.2f\n", what, el, n, lg(nodes), jumps, d, lg(step));
    for (auto &w : W) if (w.any) printf("   class %d: %ld visits (%ld below), closest 10^%.1f (map step %ld), closest relative to the counts 10^-%.1f\n", w.cl, w.n, w.neg, lg(w.best), w.atn, w.rel);
    fflush(stdout);
  };
  Vec c2; bool halt = false;
  for (; n < maxn; n++) {
    if (tr && n < ntr) { gmp_fprintf(tr, "%Zd %d", step.get_mpz_t(), cl); for (auto &z : c) gmp_fprintf(tr, " %Zd", z.get_mpz_t()); fputc('\n', tr); if (n + 1 == ntr) fclose(tr); }
    if (!(n & 1023)) { el = chrono::duration<double>(chrono::steady_clock::now() - t0).count(); if (el > sec) break; if (el > next) { report("at"); next = max(60.0, next * 1.5); } }
    look(cl, c);
    Class &q = C[cl]; Rec &R = h[hn % H]; Piece *p = nullptr;
    for (size_t i = 0; i < q.order.size(); i++) {
      Piece &z = q.p[q.order[i]]; if ((int)R.x.size() < 3) R.x.resize(3);
      if (solve(z, c, R.x)) { p = &z; if (i) swap(q.order[i], q.order[i / 2]); break; }
    }
    if (!p) { printf("no piece fits class %d\n", cl); return 3; }
    cost(*p, R.x, g); step += g;
    if (p->to < 0) { halt = true; break; }
    R.cl = cl; R.p = p; R.prev = p->last; p->last = hn++; nodes++;
    c2.resize(p->t.size());
    for (size_t k = 0; k < c2.size(); k++) { c2[k] = p->t[k][0]; for (int u = 0; u < p->nv; u++) if (p->t[k][u + 1]) c2[k] += p->t[k][u + 1] * R.x[u]; }
    R.c.swap(c); c.swap(c2); cl = p->to;
    if (n + 1 < ntr) continue;
    auto at = [&](long b) -> Rec & { return h[(hn - b) % H]; };            // at(1) = the last piece used
    for (long L = hn - 1 - R.prev; L <= 60 && 2 * L <= hn - h0; L = hn - 1 - at(L + 1).prev) {
      if (at(L).cl != cl) continue;
      bool ok = true; for (long i = 1; i <= L && ok; i++) ok = at(i).p == at(i + L).p;
      if (!ok) continue;
      bool moved = false;
      for (size_t k = 0; k < c.size() && ok; k++) { t1 = c[k] - at(L).c[k]; t2 = at(L).c[k] - at(2 * L).c[k]; if (t1 != t2) ok = false; if (t1 != 0) moved = true; }
      if (!ok || !moved) continue;
      mpz_class rounds = -1;
      for (long i = 1; i <= L; i++) for (int u = 0; u < at(i).p->nv; u++) {
        t1 = at(i + L).x[u] - at(i).x[u];
        if (t1 > 0) { mpz_fdiv_q(t2.get_mpz_t(), at(i).x[u].get_mpz_t(), t1.get_mpz_t()); if (rounds < 0 || t2 < rounds) rounds = t2; }
      }
      if (rounds < 0) { puts("a cycle that never ends: the machine does not halt"); report("end"); return 0; }
      if (rounds < 2) break;
      // steps of rounds 1 .. rounds: a cubic at most in the round, summed by its differences at rounds 1, 2, 3, 4
      mpz_class s[4]; Vec y(3);
      for (int k = 0; k < 4; k++) { s[k] = 0; for (long i = 1; i <= L; i++) { for (int u = 0; u < at(i).p->nv; u++) y[u] = at(i).x[u] + (k + 1) * (at(i).x[u] - at(i + L).x[u]);
        // the polynomial is evaluated as it is, also where y < 0; only its values on real rounds are used in the sum
        cost(*at(i).p, y, g); s[k] += g; } }
      for (int a = 1; a < 4; a++) for (int k = 3; k >= a; k--) s[k] -= s[k - 1];
      mpz_class b = rounds; for (int k = 0; k < 4; k++) { step += s[k] * b; b = b * (rounds - k - 1) / (k + 2); }
      for (size_t k = 0; k < c.size(); k++) c[k] += rounds * (c[k] - at(L).c[k]);
      nodes += rounds * L; jumps++; h0 = hn;
      if (jf && jumps <= njf) { gmp_fprintf(jf, "%Zd %Zd %d", nodes.get_mpz_t(), step.get_mpz_t(), cl); for (auto &z : c) gmp_fprintf(jf, " %Zd", z.get_mpz_t()); fputc('\n', jf); if (jumps == njf) fclose(jf); }
      break;
    }
  }
  el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  report(halt ? "HALT" : "end");
  // a digest of the state, to compare two runs
  mpz_class M = (mpz_class(1) << 61) - 1; t1 = step % M; gmp_printf("state: class %d, step mod 2^61-1 = %Zd, counts mod 2^61-1 =", cl, t1.get_mpz_t());
  for (auto &z : c) { t1 = z % M; gmp_printf(" %Zd", t1.get_mpz_t()); } puts("");
  return 0;
}
