// Allowed pieces of the tape of 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB when every run remembers the passes that wrote it.
//
//   g++ -O3 -march=native -std=c++17 -o tagged_pieces c/tagged_pieces.cpp
//   ./tagged_pieces close N H [OUT]          the closed list for windows of N runs with H remembered passes, under a minute for N + H <= 7
//   ./tagged_pieces check STEPS LIST...      pieces of the machine's own tape that are missing in one of the lists (should be 0)
//   ./tagged_pieces count STEPS              different windows of 3 to 14 runs on the machine's own tape
//   ./tagged_pieces own PASSES OUT           the pieces of the machine's own tape after every pass from step 10^6 on, run by run
//
// A run is a row of ones between single 0s (0 for an empty run).  A pass reads the runs from left to right with a state
// (pending ones p, borrow e), and its label is that state just before it reads a run.  `close` starts from the machine's tape at
// step 10^6 with no labels, goes on for 6,000 passes so that the changed part has labels, and then adds every window of N
// labelled runs that a pass can write over windows already there.  When nothing is new, the list describes every later tape, as
// long as the tail (10)^n lasts.  OUT gets the windows of four runs without labels, one per line, for the variable
// PIECES of c/tail_fall.cpp.  With H = 0 and N = 4 this is the list of c/tail_fall.cpp itself: 14,521 pieces.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef unsigned long long u64;
typedef vector<int> Runs;

// ---------- the machine ----------
enum { A, B, C, D, E, F };
struct Machine {
  int wr[12], mv[12], to[12], s = A;
  vector<unsigned char> t;
  long h, lo, hi, n = 0;
  Machine() : t(6000000) {
    const char *table = "1RB1LD0LC0RA1RA1LC1RE0LC---1RF0RD0RB";
    for (int i = 0; i < 12; i++) {
      const char *x = table + 3 * i;
      wr[i] = x[0] == '1'; mv[i] = x[1] == 'R' ? 1 : -1; to[i] = x[2] == '-' ? -1 : x[2] - 'A';
    }
    h = lo = hi = 3000000;
  }
  bool turning() const { return s == B && h > hi; } // B has just stepped off the right end
  void step() {
    int k = 2 * s + t[h];
    lo = min(lo, h); hi = max(hi, h);
    t[h] = wr[k]; h += mv[k]; s = to[k]; n++;
    if (s < 0) { printf("halt at step %ld\n", n); exit(1); }
  }
  Runs runs(long from) const { // from cell `from` to the head
    Runs r;
    int x = 0;
    for (long i = from; i < h; i++) if (t[i]) x++; else { r.push_back(x); x = 0; }
    r.push_back(x);
    return r;
  }
  Runs all_runs() const { long i = lo; while (!t[i]) i++; return runs(i); }
};

static void save(const set<Runs> &pieces, const char *file) {
  ofstream o(file);
  for (auto &p : pieces) for (size_t i = 0; i < p.size(); i++) o << p[i] << (i + 1 < p.size() ? ' ' : '\n');
}

// ---------- close ----------
static int N, H;
struct Table { // numbers for lists of numbers
  map<Runs, int> id;
  vector<Runs> list;
  int operator()(const Runs &v) { auto it = id.emplace(v, list.size()); if (it.second) list.push_back(v); return it.first->second; }
};
static Table symbols, contexts; // symbol: run, then its H labels, newest first; context: N - 1 symbols
static int length(int s) { return symbols.list[s][0]; }
static int plain(int r) { Runs v(H + 1, -1); v[0] = r; return symbols(v); }
static int written(int r, int label, int old) { // a run written by a pass with this label while it reads `old`
  Runs v = {r};
  for (int i = 0; i < H; i++) v.push_back(i ? symbols.list[old][i] : label);
  return symbols(v);
}
static int shift(int c, int s) {
  static unordered_map<u64, int> known;
  u64 k = (u64)c << 32 | s;
  auto it = known.find(k);
  if (it != known.end()) return it->second;
  Runs v(contexts.list[c].begin() + 1, contexts.list[c].end());
  v.push_back(s);
  return known[k] = contexts(v);
}

// What a pass in state (p, e) does with one run of length r; returns true if the pass ends here.
template <class Write> static bool read_run(int r, int &p, int &e, Write write) {
  int k = r - e;
  e = 0;
  while (k > 3) { write(p + 2); p = 0; k -= 3; }
  if (k == 3) p += 4;
  else if (k == 2) { p += 4; e = 1; }
  else if (k == 1) { write(p); p = 1; }
  else { write(p); return true; }
  return false;
}

static void whole_pass(Runs &tape) { // one pass on the finite tape; the regular tail behind it is left out
  int j = (int)tape.size() - 1;
  while (j >= 0 && length(tape[j])) j--;
  if (j < 1) { puts("no empty run left"); exit(1); }
  Runs out(tape.begin(), tape.begin() + j - 1);
  int p = length(tape[j - 1]) + 2, e = 0, old = tape[j - 1];
  bool end = false;
  size_t i = j + 1;
  for (; i < tape.size() && !end; i++) {
    int label = 2 * p + e;
    old = tape[i];
    end = read_run(length(old), p, e, [&](int y) { out.push_back(written(y, label, old)); });
  }
  if (end) out.insert(out.end(), tape.begin() + i, tape.end());
  else out.push_back(written(p, 2 * p + e, old));
  tape.swap(out);
}

struct Pass { int in, out, p, mode, e, left; }; // mode 0 before, 3 at the empty run, 1 reading, 2 behind the pass
struct Hash { size_t operator()(const array<int, 3> &a) const { u64 h = 1; for (int x : a) h = (h ^ (u64)x) * 0x9e3779b97f4a7c15ULL, h ^= h >> 29; return h; } };

static void close_list(const char *file) {
  Machine m;
  while (!(m.n >= 1000000 && m.turning())) m.step();
  Runs tape;
  for (int r : m.all_runs()) tape.push_back(plain(r));
  for (int i = 0; i < 6000; i++) whole_pass(tape);
  tape.insert(tape.begin(), N + 4, plain(0));

  unordered_map<int, Runs> next;
  unordered_map<int, vector<Pass>> waiting;
  unordered_set<array<int, 3>, Hash> seen;
  unordered_set<u64> windows;
  deque<pair<int, int>> fresh;
  vector<pair<Pass, int>> todo;
  set<Runs> pieces;
  auto window = [&](int c, int s) {
    if (!windows.insert((u64)c << 32 | s).second) return;
    next[c].push_back(s);
    fresh.push_back({c, s});
    Runs q;
    for (int x : contexts.list[c]) q.push_back(length(x));
    q.push_back(length(s));
    if (q.size() > 4) q.erase(q.begin(), q.end() - 4);
    pieces.insert(q);
  };
  auto node = [&](const Pass &x) {
    if (!seen.insert({x.in, x.out, x.p << 8 | x.mode << 6 | x.e << 5 | x.left}).second) return;
    waiting[x.in].push_back(x);
    for (int s : next[x.in]) todo.push_back({x, s});
  };
  auto read = [&](Pass x, int s) {
    int r = length(s), label = 2 * x.p + x.e;
    auto write = [&](int y) { window(x.out, y); x.out = shift(x.out, y); };
    x.in = shift(x.in, s);
    if (x.mode == 0) { x.mode = 3; x.p = r; node(x); return; }
    if (x.mode == 3) { if (r == 0) { x.mode = 1; x.p += 2; x.e = 0; node(x); } return; }
    if (x.mode == 2) { write(s); if (--x.left > 0) node(x); return; }
    if (r == 0) return; // a pass starts at the last empty run, so it meets none
    if (r == x.e && x.p == 0) return;
    if (read_run(r, x.p, x.e, [&](int y) { write(written(y, label, s)); })) { x.mode = 2; x.p = x.e = 0; x.left = N - 1; }
    if (x.p > 90) { puts("runs grow without limit"); exit(1); }
    node(x);
  };
  int c = contexts(Runs(tape.begin(), tape.begin() + N - 1));
  for (int i = N - 1; i < (int)tape.size() + N + 2; i++) { // the last run repeated stands for the tail
    int s = i < (int)tape.size() ? tape[i] : tape.back();
    window(c, s);
    c = shift(c, s);
  }
  while (!fresh.empty() || !todo.empty()) {
    if (!todo.empty()) { auto t = todo.back(); todo.pop_back(); read(t.first, t.second); continue; }
    auto g = fresh.front(); fresh.pop_front();
    node({g.first, g.first, 0, 0, 0, 0});
    auto ws = waiting[g.first];
    for (auto &x : ws) read(x, g.second);
  }
  set<Runs> threes;
  int longest = 0, twenty = 0;
  for (auto &p : pieces) {
    int l = *max_element(p.begin(), p.end());
    longest = max(longest, l); twenty += l >= 20;
    threes.insert(Runs(p.end() - 3, p.end()));
  }
  printf("closed: windows of %d runs, %d remembered passes: %zu labelled windows; without labels %zu triples", N, H, windows.size(), threes.size());
  if (N >= 4) printf(", %zu pieces of four, %d of them with a run of 20 or more", pieces.size(), twenty);
  printf("; longest run %d\n", longest);
  if (file) save(pieces, file);
}

// ---------- check and count ----------
static void check(long steps, int files, char **file) {
  vector<set<array<int, 4>>> lists(files);
  for (int i = 0; i < files; i++) {
    ifstream f(file[i]);
    array<int, 4> a;
    while (f >> a[0] >> a[1] >> a[2] >> a[3]) lists[i].insert(a);
  }
  set<array<int, 4>> own;
  long tapes = 0, missing = 0;
  double at = 1e6; // the first 3,000 turns after step 10^6, then one every 0.5% of the time
  for (Machine m; m.n < steps; m.step()) {
    if (m.n < at || !m.turning()) continue;
    if (++tapes > 3000) at = m.n * 1.005;
    Runs r(4, 0), x = m.all_runs();
    r.insert(r.end(), x.begin(), x.end());
    for (size_t j = 0; j + 4 <= r.size(); j++) {
      array<int, 4> a = {r[j], r[j + 1], r[j + 2], r[j + 3]};
      if (!own.insert(a).second) continue;
      for (auto &l : lists) missing += !l.count(a);
    }
  }
  printf("%ld tapes to step %ld: %zu different pieces, %ld missing in the lists\n", tapes, steps, own.size(), missing);
}

static void count(long steps) { // at every turn, the part changed since the last turn and 16 runs to the left of it
  const vector<int> sizes = {3, 4, 5, 6, 8, 10, 14};
  vector<unordered_set<u64>> found(sizes.size());
  Machine m;
  long left = m.h;
  double report = 1e6;
  for (; m.n < steps; m.step()) {
    left = min(left, m.h);
    if (!m.turning()) continue;
    if (m.n > 300000) {
      long a = left;
      for (int zeros = 0; a > m.lo && zeros < 16;) zeros += !m.t[--a];
      Runs r = m.runs(a + 1);
      while (r.size() > 14 && all_of(r.end() - 14, r.end(), [](int x) { return x == 1; })) r.pop_back();
      for (size_t k = 0; k < sizes.size(); k++)
        for (size_t i = sizes[k]; i <= r.size(); i++) {
          u64 q = 0;
          for (size_t j = i - sizes[k]; j < i; j++) q = (q ^ (r[j] + 1)) * 0x9e3779b97f4a7c15ULL, q ^= q >> 29;
          found[k].insert(q);
        }
    }
    left = m.h;
    if (m.n > report) {
      report *= 2.5;
      printf("step %.2e:", (double)m.n);
      for (size_t k = 0; k < sizes.size(); k++) printf("  %d runs: %zu", sizes[k], found[k].size());
      puts("");
      fflush(stdout);
    }
  }
}

static void own(long passes, const char *file) { // the last run is the one that ends at the right end of the tape
  Machine m;
  while (!(m.n >= 1000000 && m.turning())) m.step();
  Runs tape(8, 0), out;
  for (int r : m.all_runs()) tape.push_back(r);
  vector<char> had(1 << 24);
  set<Runs> pieces;
  long early = 0, ends = 0, report = 1000;
  auto look = [&](size_t from) {
    unsigned q = tape[from - 3] << 12 | tape[from - 2] << 6 | tape[from - 1];
    for (size_t i = from; i < tape.size(); i++) {
      q = (q << 6 | tape[i]) & 0xffffff;
      if (!had[q]) { had[q] = 1; pieces.insert(Runs(tape.begin() + i - 3, tape.begin() + i + 1)); }
    }
  };
  look(3);
  for (long n = 1; n <= passes; n++) {
    size_t j = tape.size() - 1;
    while (tape[j]) j--;
    if (j < 9) { puts("no empty run left"); break; }
    int p = tape[j - 1] + 2, e = 0;
    bool end = false;
    size_t i = j + 1;
    out.clear();
    for (; i < tape.size() && !end; i++) end = read_run(tape[i], p, e, [&](int y) { out.push_back(y); });
    if (end) { early++; out.insert(out.end(), tape.begin() + i, tape.end()); }
    else { ends++; out.push_back(p); }
    tape.resize(j - 1);
    tape.insert(tape.end(), out.begin(), out.end());
    look(j - 1);
    if (n == report || n == passes) {
      printf("%ld passes, %ld of them to the right end: %zu pieces\n", n, ends, pieces.size());
      fflush(stdout);
      report *= 2;
    }
  }
  save(pieces, file);
}

int main(int argc, char **argv) {
  string mode = argc > 2 ? argv[1] : "";
  if (mode == "close" && argc > 3) { N = atoi(argv[2]); H = atoi(argv[3]); close_list(argc > 4 ? argv[4] : nullptr); }
  else if (mode == "check" && argc > 3) check((long)atof(argv[2]), argc - 3, argv + 3);
  else if (mode == "count") count((long)atof(argv[2]));
  else if (mode == "own" && argc > 3) own((long)atof(argv[2]), argv[3]);
  else puts("usage: tagged_pieces close N H [OUT] | check STEPS LIST... | count STEPS | own PASSES OUT");
  fflush(stdout);
  _Exit(0);
}
