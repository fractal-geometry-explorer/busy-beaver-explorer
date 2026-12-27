// Exact accelerated run of 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA, pass by pass, with counts of any size: the
// method of c/pass/fast_run.py in C++.  The tape is kept as blocks w^n (words of 1 to 3 cells); the head crosses a block in one
// go; a loop of rounds inside a pass is skipped when the same words come back twice with the same change of the
// counts, for as long as every shrinking count stays above a margin; so are the main loops of 5 to 8 passes.
// A count is a shared large number plus a small offset, so that a step costs the same whatever the size.
//
// fastrun run SECONDS                        from blank tape
// fastrun random RUNS SEED D BLOCKS PASSES   from RUNS standard tapes with BLOCKS ordinary blocks and random counts of
//                                            exactly D digits, PASSES passes each: how many halt, how many end in a loop
//                                            of passes that grows for ever, and how often two or more neighbouring blocks
//                                            0 a b^y a^z have only small counts (y, z < 28)
// fastrun test N SEED                        random standard tapes: prints the start and the tape after some passes
//                                            (compared with a plain simulator by check_fastrun.py)
//
// build: g++ -O2 -march=native -o fastrun fastrun.cpp -lgmp
#include <gmp.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef int64_t i64;

static void die(const char *m) { printf("ERROR: %s\n", m); fflush(stdout); exit(3); }

// ---- counts
struct Big { mpz_t z; i64 refs; };
static const i64 LIM = (i64)1 << 60;
struct Count {                       // *b + o; b = 0: a small number, |o| < 2^60; otherwise |value| >= 2^60
  Big *b; i64 o;
  Count(i64 x = 0) : b(0), o(x) {}
  Count(const Count &c) : b(c.b), o(c.o) { if (b) b->refs++; }
  Count(Count &&c) : b(c.b), o(c.o) { c.b = 0; }
  Count &operator=(const Count &c) { if (c.b) c.b->refs++; drop(); b = c.b; o = c.o; return *this; }
  Count &operator=(Count &&c) { if (this != &c) { drop(); b = c.b; o = c.o; c.b = 0; } return *this; }
  ~Count() { drop(); }
  void drop() { if (b && !--b->refs) { mpz_clear(b->z); delete b; } b = 0; }
  bool small() const { return !b; }
  bool is(i64 x) const { return !b && o == x; }
  bool neg() const { return b ? mpz_sgn(b->z) < 0 : o < 0; }
  bool atLeast(i64 x) const { return b ? mpz_sgn(b->z) > 0 : o >= x; }
};
static void getz(mpz_t r, const Count &c) {
  if (c.b) { mpz_set(r, c.b->z); if (c.o >= 0) mpz_add_ui(r, r, c.o); else mpz_sub_ui(r, r, -c.o); }
  else mpz_set_si(r, c.o);
}
static Count mk(const mpz_t z) {
  if (mpz_sizeinbase(z, 2) <= 60) return Count(mpz_get_si(z));
  Count c; c.b = new Big; c.b->refs = 1; mpz_init_set(c.b->z, z); return c;
}
static mpz_t t1, t2, t3;
static void norm(Count &c) {
  if (c.o > -LIM && c.o < LIM && !c.b) return;
  if (c.b && c.o > -LIM / 2 && c.o < LIM / 2 && mpz_sizeinbase(c.b->z, 2) > 62) return;
  getz(t1, c); c = mk(t1);
}
static void add(Count &c, const Count &d) {
  if (!d.b) { c.o += d.o; norm(c); return; }
  if (!c.b) { i64 o = c.o; c = d; c.o += o; norm(c); return; }
  mpz_add(t1, c.b->z, d.b->z); i64 o = c.o + d.o;
  if (o >= 0) mpz_add_ui(t1, t1, o); else mpz_sub_ui(t1, t1, -o);
  c = mk(t1);
}
static Count sub(const Count &a, const Count &b) {
  if (a.b == b.b) { Count c(a.o - b.o); norm(c); return c; }
  getz(t1, a); getz(t2, b); mpz_sub(t1, t1, t2); return mk(t1);
}
static bool same(const Count &a, const Count &b) {
  if (a.b == b.b) return a.o == b.o;
  if (!a.b || !b.b) return false;
  getz(t1, a); getz(t2, b); return mpz_cmp(t1, t2) == 0;
}

// ---- the machine
enum { A_, B_, C_, D_, E_, F_ };
static const int WR[6][2] = {{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}};
static const int MV[6][2] = {{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}};
static const int NX[6][2] = {{B_,-1},{C_,D_},{B_,E_},{B_,C_},{D_,F_},{D_,A_}};
struct Halt {};
struct Forever {};                   // a loop of passes in which no count shrinks

// words of 1 to 3 cells, far to near, as 1 followed by the cells in binary (10 = 0b110)
typedef unsigned char Word;
static inline int len(Word w) { return w < 4 ? 1 : w < 8 ? 2 : 3; }
static inline int cell(Word w, int i) { return w >> (len(w) - 1 - i) & 1; }   // i = 0: farthest
static Word word(const char *s) { int w = 1; for (; *s; s++) w = 2 * w + (*s - '0'); return w; }
static signed char crossTab[6][2][16];
static void fillCross() {
  for (int q = 0; q < 6; q++) for (int d = 0; d < 2; d++) for (int w = 2; w < 16; w++) {
    int L = len(w), c[3], i = 0, s = q; for (int k = 0; k < L; k++) c[k] = cell(w, L - 1 - k);
    int r = 0;
    for (int n = 0; n < 60; n++) {
      if (i < 0) break;
      if (i >= L) { if (s == q) { r = 1; for (int k = 0; k < L; k++) r = 2 * r + c[k]; } break; }
      int a = c[i]; if (WR[s][a] < 0) break;
      c[i] = WR[s][a]; i += MV[s][a] * (d ? 1 : -1); s = NX[s][a];
    }
    crossTab[q][d][w] = r;
  }
}
struct Block { Word w; Count n; };
typedef vector<Block> Stack;         // the end nearest to the head last
static void tidy(Stack &S);
static void push(Stack &S, Word w, Count n) {
  if (n.is(0)) return;
  int L = len(w);
  if (L == 1) {
    if (!S.empty() && S.back().w == w && S.back().n.atLeast(4)) { add(S.back().n, n); return; }
    if (n.atLeast(4)) {
      while (!S.empty() && S.back().w == w && S.back().n.is(1)) { S.pop_back(); add(n, 1); }
      S.push_back({w, n}); return;
    }
    for (i64 i = n.o; i > 0; i--) { S.push_back({w, 1}); tidy(S); }
    return;
  }
  for (;;) {
    Word near = 2 + cell(w, L - 1);
    if (!S.empty() && S.back().n.is(1) && S.back().w == near) {      // x (y x)^n = (x y)^n x
      S.pop_back();
      Word v = 1; v = 2 * v + (near & 1); for (int i = 0; i < L - 1; i++) v = 2 * v + cell(w, i);
      push(S, v, n); push(S, near, 1); return;
    }
    if (!S.empty() && S.back().w == w) { add(S.back().n, n); return; }
    bool any = false;
    while (S.size() >= (size_t)L) {
      bool eq = true;
      for (int i = 0; i < L && eq; i++) { Block &e = S[S.size() - L + i]; eq = e.w == 2 + cell(w, i) && e.n.is(1); }
      if (!eq) break;
      S.resize(S.size() - L); add(n, 1); any = true;
    }
    if (!S.empty() && S.back().w == w) { add(S.back().n, n); return; }
    if (any && !S.empty() && S.back().n.is(1) && S.back().w == near) continue;
    S.push_back({w, n}); return;
  }
}
static void tidy(Stack &S) {
  int t[7], c = 0;                   // t[0]: nearest
  for (size_t i = S.size(); i-- > 0 && c < 6;) { if (!S[i].n.is(1) || len(S[i].w) != 1) break; t[c++] = S[i].w & 1; }
  if (c >= 4 && t[0] == t[1] && t[1] == t[2] && t[2] == t[3]) { Word w = 2 + t[0]; S.resize(S.size() - 4); push(S, w, 4); return; }
  for (int L = 2; L <= 3; L++) if (c >= L) {
    Word w = 1; bool mixed = false;
    for (int i = L - 1; i >= 0; i--) { w = 2 * w + t[i]; mixed |= t[i] != t[0]; }
    if (S.size() > (size_t)L && S[S.size() - L - 1].w == w) { S.resize(S.size() - L); add(S.back().n, 1); return; }
    if (c >= 2 * L && mixed) {
      bool eq = true; for (int i = 0; i < L; i++) eq &= t[i] == t[i + L];
      if (eq) { S.resize(S.size() - 2 * L); push(S, w, 2); return; }
    }
  }
}
static int pop(Stack &S) {
  if (S.empty()) return 0;
  Block &e = S.back(); Word w = e.w; int L = len(w);
  if (L == 1) {
    if (e.n.is(1)) S.pop_back();
    else if (e.n.is(4)) { S.pop_back(); for (int i = 0; i < 3; i++) S.push_back({w, 1}); }
    else add(e.n, -1);
    return w & 1;
  }
  if (!e.n.atLeast(3)) {
    bool two = e.n.is(2); S.pop_back();
    if (two) for (int i = 0; i < L; i++) S.push_back({(Word)(2 + cell(w, i)), 1});
  } else add(e.n, -1);
  for (int i = 0; i < L - 1; i++) S.push_back({(Word)(2 + cell(w, i)), 1});
  return w & 1;
}
static bool blank(const Stack &S) {
  for (size_t i = 0; i < S.size(); i++) if (S[i].w & ((1 << len(S[i].w)) - 1)) return false;
  return true;
}
static string nearCells(const Stack &S, size_t k) {
  string o;
  for (size_t i = S.size(); i-- > 0 && o.size() < k;) {
    i64 n = S[i].n.small() ? min<i64>(S[i].n.o, k) : k; int L = len(S[i].w);
    while (n-- && o.size() < k) for (int j = L - 1; j >= 0; j--) o += '0' + cell(S[i].w, j);
  }
  o.resize(k, '0'); return o;
}
static uint64_t hashSig(int q, const Stack &L, const Stack &R) {
  uint64_t h = 1469598103934665603ull + q;
  for (const Block &e : L) h = (h ^ e.w) * 1099511628211ull, h ^= h >> 29;
  h = (h ^ 77) * 1099511628211ull;
  for (const Block &e : R) h = (h ^ e.w) * 1099511628211ull, h ^= h >> 29;
  return h;
}

static const i64 MARGIN = 16;
// k = the least (a - margin) / -d over the shrinking counts; false when k <= 0
static bool times(vector<Count *> &v, const vector<Count> &d, i64 margin, Count &k) {
  bool have = false;
  for (size_t i = 0; i < v.size(); i++) if (d[i].neg()) {
    getz(t1, *v[i]); mpz_sub_ui(t1, t1, margin); if (mpz_sgn(t1) <= 0) return false;
    if (d[i].small()) mpz_fdiv_q_ui(t2, t1, -d[i].o); else { getz(t3, d[i]); mpz_neg(t3, t3); mpz_fdiv_q(t2, t1, t3); }
    Count c = mk(t2);
    if (!have || sub(c, k).neg()) k = c;
    have = true;
  }
  if (!have || !k.atLeast(1)) return false;
  mpz_t kz; mpz_init(kz); getz(kz, k);
  for (size_t i = 0; i < v.size(); i++) if (!d[i].is(0)) {
    if (d[i].small()) mpz_mul_si(t1, kz, d[i].o); else { getz(t3, d[i]); mpz_mul(t1, kz, t3); }
    Count c = mk(t1); add(*v[i], c);
  }
  mpz_clear(kz);
  return true;
}

struct Machine {
  Stack L, R; int q = A_, d = 1; long births = 0, unsafe = 0, moves = 0, inner = 0;
  struct Seen { uint64_t h; vector<Count> v, dv; bool two; };
  vector<Seen> seen;
  void begin(const vector<pair<const char *, Count>> &right) {      // B at the left end of a tape given from left to right
    L.clear(); R.clear(); q = B_; d = 1;
    for (size_t i = right.size(); i-- > 0;) { string s(right[i].first); push(R, word(string(s.rbegin(), s.rend()).c_str()), right[i].second); }
  }
  void pass() {                                                       // to the next left-end event
    seen.clear(); bool fresh = true; long lim = 100000000;
    for (;;) {
      if (!--lim) die("no left-end event");
      moves++;
      Stack &a = d == 1 ? R : L, &b = d == 1 ? L : R;
      if (!a.empty() && (a.back().w > 3 || a.back().n.atLeast(4))) {
        int r = crossTab[q][d == 1][a.back().w];
        if (r) { Count n = std::move(a.back().n); a.pop_back(); push(b, r, std::move(n)); continue; }
      }
      int c = pop(a);
      if (q == B_ && !c && !fresh && blank(L)) { L.clear(); push(R, 2, 1); d = 1; return; }
      if (q == D_ && !c && nearCells(R, 2) == "11") {
        births++;
        bool ok = nearCells(L, 9) == "110101001";
        if (ok) { Stack S = L; for (int i = 0; i < 9; i++) pop(S); ok = blank(S); }
        if (!ok) unsafe++;
      }
      if (WR[q][c] < 0) throw Halt();
      int w = WR[q][c], m = MV[q][c]; q = NX[q][c]; fresh = false;
      if (m == d) { push(b, 2 + w, 1); continue; }
      push(a, 2 + w, 1); d = m;
      if (m == 1) round();
    }
  }
  vector<Count *> ptrs() { vector<Count *> v; for (Block &e : L) v.push_back(&e.n); for (Block &e : R) v.push_back(&e.n); return v; }
  void round() {                                                      // a turn at the left: look for a loop of rounds
    uint64_t h = hashSig(q, L, R); vector<Count *> v = ptrs();
    for (size_t i = seen.size(); i-- > 0;) if (seen[i].h == h && seen[i].v.size() == v.size()) {
      Seen &s = seen[i]; vector<Count> dv; bool eq = s.two, neg = false;
      for (size_t j = 0; j < v.size(); j++) { dv.push_back(sub(*v[j], s.v[j])); neg |= dv[j].neg(); if (eq && !same(dv[j], s.dv[j])) eq = false; }
      Count k;
      if (eq && neg && times(v, dv, MARGIN, k)) { seen.erase(seen.begin() + i); inner++; return; }
      for (size_t j = 0; j < v.size(); j++) s.v[j] = *v[j];
      s.dv.swap(dv); s.two = true; return;
    }
    Seen s; s.h = h; s.two = false; for (Count *c : v) s.v.push_back(*c); seen.push_back(std::move(s));
  }
};

// main loops: the same words after p passes, twice, with the same change of the counts
struct Loops {
  struct H { uint64_t h; vector<Count> v; }; vector<H> hist; long skips = 0;
  bool skip(Stack &R) {
    static const Stack none; H x; x.h = hashSig(0, none, R); for (Block &e : R) x.v.push_back(e.n);
    hist.push_back(std::move(x)); if (hist.size() > 60) hist.erase(hist.begin(), hist.begin() + 40);
    size_t n = hist.size();
    for (size_t p = 5; p <= 8; p++) if (n > 2 * p && hist[n - 1].h == hist[n - 1 - 2 * p].h) {
      bool ok = true; for (size_t j = 0; j < p && ok; j++) ok = hist[n - 1 - j].h == hist[n - 1 - j - p].h;
      if (!ok) continue;
      H &a = hist[n - 1], &b = hist[n - 1 - p], &c = hist[n - 1 - 2 * p]; vector<Count> d; bool any = false, neg = false;
      for (size_t i = 0; i < a.v.size() && ok; i++) { d.push_back(sub(a.v[i], b.v[i])); any |= !d[i].is(0); neg |= d[i].neg(); ok = same(d[i], sub(b.v[i], c.v[i])); }
      if (!ok || !any) continue;
      if (!neg) throw Forever();
      vector<Count *> v; for (Block &e : R) v.push_back(&e.n);
      Count k; if (times(v, d, 60, k)) { hist.clear(); skips++; return true; }
    }
    return false;
  }
};

static string tokens(const Stack &R, i64 cap) {       // the tape in words a = 10, b = 110, single 0s and 1s, counts cut to cap
  string c;
  for (size_t i = R.size(); i-- > 0;) { i64 n = R[i].n.small() ? min<i64>(R[i].n.o, cap) : cap; int L = len(R[i].w);
    while (n--) for (int j = L - 1; j >= 0; j--) c += '0' + cell(R[i].w, j); }
  c += "00"; string o;
  for (size_t i = 0; i + 2 < c.size();) {
    if (c[i] == '0') { o += '0'; i++; } else if (c[i + 1] == '0') { o += 'a'; i += 2; } else if (c[i + 2] == '0' && i + 3 < c.size()) { o += 'b'; i += 3; } else { o += '1'; i++; } }
  while (!o.empty() && o.back() == '0') o.pop_back();
  return o.empty() ? o : o.substr(1);
}
// ordinary blocks 0 a b^y a^z between the head (a^x, 0 a^x or a 0 a^x) and the tail
static int ordinary(const string &o) {
  size_t i = 0, j; j = i + (o[0] == 'a'); 
  auto run = [&](size_t p) { while (p < o.size() && o[p] == 'a') p++; return p; };
  size_t e = 0;
  if (j < o.size() && o[j] == '0' && run(j + 1) > j + 1 && run(j + 1) < o.size() && o[run(j + 1)] == '0') e = run(j + 1);
  else if (o[0] == '0' && run(1) > 1 && run(1) < o.size() && o[run(1)] == '0') e = run(1);
  else if (run(0) < o.size() && o[run(0)] == '0') e = run(0);
  int k = -1; for (size_t p = e; p + 1 < o.size(); p++) k += o[p] == '0' && o[p + 1] == 'a';
  return k;
}
// the most neighbouring blocks 0 a b^y a^z behind the head and before the tail with y >= 1 and y, z < 28
static int smallRow(const string &o) {
  int row = 0, best = 0;
  for (size_t i = 0; i + 1 < o.size();) {
    if (o[i] != '0' || o[i + 1] != 'a') { i++; continue; }
    size_t j = i + 2, y = 0, z = 0; while (j < o.size() && o[j] == 'b') y++, j++; while (j < o.size() && o[j] == 'a') z++, j++;
    if (y && i > 0 && j + 1 < o.size()) { row = y < 28 && z < 28 ? row + 1 : 0; best = max(best, row); } else if (!y) row = 0;
    i = j;
  }
  return best;
}
static string show(const string &o) {
  string r; for (size_t i = 0; i < o.size();) { size_t j = i; while (j < o.size() && o[j] == o[i]) j++; r += o[i]; if (j - i > 1) r += j - i < 28 ? "^" + to_string(j - i) : "^N"; r += ' '; i = j; } return r;
}
static size_t bits(const Stack &R) { size_t b = 0; for (const Block &e : R) { getz(t1, e.n); b = max(b, mpz_sizeinbase(t1, 2)); } return b; }

int main(int c, char **a) {
  mpz_init(t1); mpz_init(t2); mpz_init(t3); fillCross();
  if (c < 3) return 2;
  string cmd = a[1];
  if (cmd == "run") {
    double secs = atof(a[2]); Machine m; Loops lp; map<int, long> cnt, rows; clock_t t0 = clock(), shown = t0; long n = 0; size_t mx = 0;
    try { for (;;) {
      m.pass(); n++;
      string o = tokens(m.R, 30); int k = ordinary(o); rows[smallRow(o)]++;
      if (!cnt[k]++ && k >= 0) printf("%d ordinary blocks first at pass %ld, about 2^%zu cells: %s\n", k, n, bits(m.R), show(o).c_str());
      mx = max(mx, m.R.size()); lp.skip(m.R);
      if ((n & 255) == 0) { clock_t t = clock(); bool end = (t - t0) / (double)CLOCKS_PER_SEC > secs;
        if (end || t - shown > 10 * CLOCKS_PER_SEC) { shown = t;
          printf("t %.0f passes %ld largest count 2^%zu loops of passes %ld of rounds %ld moves %ld births %ld unsafe %ld; tapes by ordinary blocks", (t - t0) / (double)CLOCKS_PER_SEC, n, bits(m.R), lp.skips, m.inner, m.moves, m.births, m.unsafe);
          for (auto &p : cnt) printf(" %d:%ld", p.first, p.second); printf("; by small neighbours"); for (auto &p : rows) printf(" %d:%ld", p.first, p.second); printf("\n"); fflush(stdout); }
        if (end) break; }
    } } catch (Forever) { printf("LOOPS FOR EVER from pass %ld, largest count 2^%zu: %s\n", n, bits(m.R), show(tokens(m.R, 30)).c_str()); return 11; }
    catch (Halt) { printf("HALT in pass %ld, largest count 2^%zu\n", n + 1, bits(m.R)); return 10; }
    return 0;
  }
  mt19937_64 rng(atol(a[3]));
  auto digits = [&](int D) { mpz_set_ui(t1, 0); for (int i = 0; i < D; i++) { mpz_mul_ui(t1, t1, 10); mpz_add_ui(t1, t1, i ? rng() % 10 : 1 + rng() % 9); } return mk(t1); };
  if (cmd == "random" && c >= 7) {
    long runs = atol(a[2]), P = atol(a[6]); int D = atoi(a[4]), K = atoi(a[5]); long halts = 0, uns = 0, loops = 0; map<int, long> cnt, rows; size_t sum = 0;
    for (long z = 0; z < runs; z++) {
      Machine m; Loops lp; vector<pair<const char *, Count>> t; t.push_back({"0", 1}); t.push_back({"10", digits(D)});
      for (int i = 0; i < K; i++) { t.push_back({"0", 1}); t.push_back({"10", 1}); t.push_back({"110", digits(D)}); t.push_back({"10", digits(D)}); }
      t.push_back({"0", 1}); t.push_back({"10", 1}); t.push_back({"110", digits(D)}); t.push_back({"1", 1});
      m.begin(t); long n = 0; int mx = -1;
      try { for (; n < P; n++) { m.pass(); string o = tokens(m.R, 30); mx = max(mx, ordinary(o)); rows[smallRow(o)]++; lp.skip(m.R); } } catch (Forever) { loops++; if (loops == 1) printf("  loop: %s\n", show(tokens(m.R, 30)).c_str()); }
      catch (Halt) { halts++; }
      uns += m.unsafe > 0; cnt[mx]++; sum += bits(m.R);
    }
    printf("D %d blocks %d: %ld runs, %ld halt, %ld loop for ever, %ld with an unsafe birth, mean end size 2^%zu; most ordinary blocks", D, K, runs, halts, loops, uns, sum / runs);
    for (auto &p : cnt) printf(" %d:%ld", p.first, p.second);
    printf("; tapes by small neighbours"); for (auto &p : rows) printf(" %d:%ld", p.first, p.second); printf("\n");
    return 0;
  }
  if (cmd == "test") {
    for (long z = atol(a[2]); z > 0; z--) {
      static const int KS[3] = {5, 12, 40}; int K = KS[rng() % 3]; Machine m; vector<pair<const char *, Count>> t;
      t.push_back({"0", 1}); t.push_back({"10", (i64)(rng() % (3 * K))});
      for (int i = rng() % 5; i > 0; i--) { t.push_back({"0", 1}); t.push_back({"10", 1}); t.push_back({"110", (i64)(rng() % K)}); t.push_back({"10", (i64)(rng() % 2 ? rng() % K : 0)}); }
      t.push_back({"0", 1}); t.push_back({"10", 1}); t.push_back({"110", (i64)(rng() % K)}); t.push_back({"1", 1});
      int P = rng() % 6 + 1; for (auto &p : t) for (i64 i = 0; i < p.second.o; i++) printf("%s", p.first);
      printf(" %d ", P); m.begin(t); 
      try { for (int i = 0; i < P; i++) m.pass(); for (size_t i = m.R.size(); i-- > 0;) for (i64 n = m.R[i].n.o; n > 0; n--) for (int j = len(m.R[i].w) - 1; j >= 0; j--) putchar('0' + cell(m.R[i].w, j)); printf("\n"); }
      catch (Halt) { printf("HALT\n"); }
    }
    return 0;
  }
  return 2;
}
