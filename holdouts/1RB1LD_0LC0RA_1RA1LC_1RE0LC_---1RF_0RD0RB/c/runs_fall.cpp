// Second, independent search: how far can the tail (10)^n of 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB fall?
// It works on runs of ones and whole passes; c/tail_fall.cpp works on cells and single machine steps.
//
//   g++ -O3 -march=native -std=c++17 -pthread -o runs_fall c/runs_fall.cpp
//   ./runs_fall close PIECES LIMIT KEEP LOG2SPILL THREADS [SECONDS]
//   ./runs_fall list PIECES                 checks that no pass can write a piece that is not in the list
//   ./runs_fall rule                        checks the rule for a pass against the machine, for all run lengths that can occur
//   ./runs_fall model STEPS                 compares the rule for a pass with the machine, whole tapes, at every turn at the right end
//   ./runs_fall test PIECES SECONDS         compares the steps of the search with passes on random allowed tapes
//
// Tape: runs r1 r2 ... separated by single 0s (0 = empty run), the last ones being the tail 1 1 1 ... .
// Pass: starts at the last empty run, takes the run before it (r), and goes right with pending ones p = r + 2 and borrow e = 0.
//   It reads a run r:  k = r - e;  while k > 3 write p + 2, set p = 0, k -= 3;  k = 3: p += 4;  k = 2: p += 4, e = 1;
//   k = 1: write p, p = 1;  k = 0: write p, the pass ends here.  In the tail: e = 0 writes p and leaves the tail as it was; e = 1 writes p and takes one copy.
// Allowed tape: every four neighbouring runs are in the list PIECES.  Context: the last three whole runs, and the ones of the next run read so far.
// Case (S, w, v): an allowed tape whose left part ends in a context of S; then w[0] more ones, which end that run; then the runs w[1], w[2], ...;
//   then at least n + v copies.  n is any starting value.
// A pass that arrives from the left part has written whole runs and has p ones pending: that is again a context.  What it has read of the
//   current run is k = -1 (nothing, one borrowed), 0, 1, 2 or 3.
// If every case reached is covered by a case that has been followed, no allowed tape loses more than the largest -v.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <sys/mman.h>
#include <unistd.h>
using namespace std;
typedef uint64_t u64;
typedef vector<int> Runs;

// ---------- the rule for a pass ----------
struct Pass { int p, e; };
template <class Out> static bool read_run(Pass &s, int r, Out out) { // true: the pass ends in this run
  int k = r - s.e;
  s.e = 0;
  for (; k > 3; k -= 3) { out(s.p + 2); s.p = 0; }
  switch (k) {
    case 3: s.p += 4; return false;
    case 2: s.p += 4; s.e = 1; return false;
    case 1: out(s.p); s.p = 1; return false;
    default: out(s.p); return true;
  }
}
static bool pass_on(Runs &t, long &tail) { // one pass on runs + tail; false if it cannot start or the tail is used up
  int j = (int)t.size() - 1;
  while (j >= 0 && t[j]) j--;
  if (j < 1) return false;
  Pass s{t[j - 1] + 2, 0};
  Runs o(t.begin(), t.begin() + j - 1);
  bool end = false;
  size_t i = j + 1;
  for (; i < t.size() && !end; i++) end = read_run(s, t[i], [&](int y) { o.push_back(y); });
  if (end) o.insert(o.end(), t.begin() + i, t.end());
  else { if (s.e && --tail < 0) return false; o.push_back(s.p); }
  while (!o.empty() && o.back() == 1) { o.pop_back(); tail++; }
  t.swap(o);
  return true;
}

// ---------- allowed tapes ----------
static int NC, W; // contexts, words of a set
typedef vector<u64> Set;
static vector<array<int, 4>> ctx;            // three runs, ones of the next
static vector<array<int, 2>> next_;          // context -> after a 0, after a 1
static vector<vector<int>> opened;           // context with no ones yet -> contexts before the 0 (their number of ones is the last whole run)
static map<array<int, 4>, int> ctx_id;
static int find_ctx(const array<int, 4> &c) { auto it = ctx_id.find(c); return it == ctx_id.end() ? -1 : it->second; }
static void contexts(const char *file, int limit) {
  ifstream f(file);
  set<array<int, 4>> ps;
  for (array<int, 4> a; f >> a[0] >> a[1] >> a[2] >> a[3];) if (*max_element(a.begin(), a.end()) < limit) ps.insert(a);
  for (auto &a : ps) for (int n = 0; n <= a[3]; n++) if (ctx_id.emplace(array<int, 4>{a[0], a[1], a[2], n}, ctx.size()).second) ctx.push_back({a[0], a[1], a[2], n});
  NC = ctx.size(); W = (NC + 63) / 64;
  next_.resize(NC); opened.resize(NC);
  for (int i = 0; i < NC; i++) {
    auto c = ctx[i];
    next_[i][1] = find_ctx({c[0], c[1], c[2], c[3] + 1});
    next_[i][0] = ps.count(c) ? find_ctx({c[1], c[2], c[3], 0}) : -1;
    if (next_[i][0] >= 0) opened[next_[i][0]].push_back(i);
  }
  printf("%zu pieces, %d contexts\n", ps.size(), NC);
}
static int go(int c, int bit) { return c < 0 ? -1 : next_[c][bit]; }
static int ones(int c, int n) { while (n-- > 0) c = go(c, 1); return c; }

// What the passes that start in the left part can do to it before one of them leaves it: from context a to context b, with b's ones pending, and k.
// If a pass ends on the way, there is no empty run between that place and the end of the left part, so the next pass comes from the left of
// that place.  It is joined on there, where the context is known.
static vector<vector<pair<int, int>>> arrive; // a -> (b, k)
static void relation() {
  struct N { int in, out, k; };
  vector<set<pair<int, int>>> seen(NC);
  vector<vector<int>> waiting(NC); // contexts a in which a pass ended and left b
  set<pair<int, int>> joined;
  vector<N> todo;
  arrive.assign(NC, {});
  auto add = [&](int in, int out, int k) { if (in >= 0 && out >= 0 && seen[in].insert({out, k}).second) { arrive[in].push_back({out, k}); todo.push_back({in, out, k}); } };
  for (int c = 0; c < NC; c++) add(go(go(c, 0), 0), ones(c, 2), 0); // c 0 0: the run of c, then an empty run
  while (!todo.empty()) {
    N x = todo.back(); todo.pop_back();
    for (int a : vector<int>(waiting[x.in])) add(a, x.out, x.k);
    // one more 1
    if (x.k == 3) add(go(x.in, 1), go(ones(x.out, 2), 0), 1); // writes p + 2; the next run starts with none pending
    else add(go(x.in, 1), x.out, x.k + 1);
    // the run ends; it is not empty, because the pass started at the last empty run
    if (!ctx[x.in][3]) continue;
    int in = go(x.in, 0);
    if (x.k == 3) add(in, ones(x.out, 4), 0);
    else if (x.k == 2) add(in, ones(x.out, 4), -1);
    else if (x.k == 1) add(in, ones(go(x.out, 0), 1), 0);
    else if (x.k == 0) {
      int out = go(x.out, 0);
      if (in < 0 || out < 0 || !joined.insert({in, out}).second) continue;
      waiting[out].push_back(in);
      for (auto y : vector<pair<int, int>>(arrive[out])) add(in, y.first, y.second);
    }
  }
  size_t n = 0;
  for (auto &x : arrive) n += x.size();
  printf("%zu ways through a left part\n", n);
}

// Is the list closed?  Every pass over every tape made of listed pieces must write listed pieces only.  The tail is read as runs of 1.
static void closed_list() {
  struct N { int in, out, k; }; // k = 9: the pass has ended, the rest stays as it is until both contexts agree
  set<array<int, 3>> seen;
  vector<N> todo;
  long escapes = 0;
  auto add = [&](int in, int out, int k) {
    if (in < 0) return;
    if (k != 9 && !ctx[in][3] && go(in, 1) < 0) return; // only an empty run can follow, so the pass did not start at the last one
    if (out < 0) { escapes++; return; }
    if (seen.insert({in, out, k}).second) todo.push_back({in, out, k}); };
  for (int c = 0; c < NC; c++) add(go(go(c, 0), 0), ones(c, 2), 0);
  while (!todo.empty()) {
    N x = todo.back(); todo.pop_back();
    if (x.k == 9) { if (x.in != x.out) { add(go(x.in, 1), go(x.out, 1), 9); add(go(x.in, 0), go(x.out, 0), 9); } continue; }
    if (x.k == 3) add(go(x.in, 1), go(ones(x.out, 2), 0), 1); else add(go(x.in, 1), x.out, x.k + 1);
    if (ctx[x.in] == array<int, 4>{1, 1, 1, 0} && x.k == 0) { int e = go(x.out, 0); if (e < 0) escapes++; } // the right end: p is written
    if (!ctx[x.in][3]) continue;
    int in = go(x.in, 0);
    if (x.k == 3) add(in, ones(x.out, 4), 0);
    else if (x.k == 2) add(in, ones(x.out, 4), -1);
    else if (x.k == 1) add(in, ones(go(x.out, 0), 1), 0);
    else if (x.k == 0) add(in, go(x.out, 0), 9);
  }
  printf("%zu situations of a pass, %ld times something not in the list was written: %s\n", seen.size(), escapes, escapes ? "NOT CLOSED" : "the list is closed");
}

// ---------- numbered sets of contexts ----------
struct SetHash { size_t operator()(const Set &b) const { u64 h = 7; for (u64 x : b) { h = (h + x) * 0xd6e8feb86659fd93ULL; h ^= h >> 32; } return h; } };
static const int MAXS = (1 << 20) - 2;
static u64 *store_;
static atomic<int> nsets{0};
static unordered_multimap<u64, int> ids[256];
static mutex locks[256];
static const u64 *members(int s) { return store_ + (size_t)s * W; }
static int number(const Set &b) {
  if (all_of(b.begin(), b.end(), [](u64 x) { return x == 0; })) return -1;
  u64 h = SetHash()(b); int z = h & 255;
  lock_guard<mutex> g(locks[z]);
  auto r = ids[z].equal_range(h);
  for (auto it = r.first; it != r.second; ++it) if (equal(b.begin(), b.end(), members(it->second))) return it->second;
  int n = nsets++;
  if (n >= MAXS) { puts("too many sets"); fflush(stdout); _Exit(3); }
  copy(b.begin(), b.end(), store_ + (size_t)n * W);
  ids[z].emplace(h, n);
  return n;
}
static bool part_of(int a, int b) { if (a == b) return true; const u64 *x = members(a), *y = members(b); for (int i = 0; i < W; i++) if (x[i] & ~y[i]) return false; return true; }
template <class F> static void each(int s, F f) { const u64 *x = members(s); for (int i = 0; i < W; i++) for (u64 y = x[i]; y; y &= y - 1) f(i * 64 + __builtin_ctzll(y)); }
static void put(Set &b, int i) { if (i >= 0) b[i >> 6] |= 1ULL << (i & 63); }

// ---------- known cases: 2^26 rows of 16 entries, 38 bits of the hash + 20 bits set + 6 bits copies lost; full rows spill over ----------
static void *zeros(size_t n) { void *p = mmap(nullptr, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (p == MAP_FAILED) { puts("no memory"); exit(1); } madvise(p, n, MADV_HUGEPAGE); return p; }
static atomic<u64> *row, *spill, *rowmark, *spillmark; // spill: pairs hash, value
static u64 SP;
static atomic<long> known{0}, spilled{0};
static const u64 START = 0x243f6a8885a308d3ULL;
static u64 add_cell(u64 h, int bit) { h = (h ^ (u64)(bit + 1)) * 0xbf58476d1ce4e5b9ULL; h ^= h >> 29; h *= 0x94d049bb133111ebULL; h ^= h >> 32; return h; } // one to one in h
static u64 rowof(u64 h) { return h >> 38 << 4; }
static bool covers(u64 val, int s, int lost, bool other) { int l = val & 63, c = (int)(val >> 6 & 0xfffff) - 1; if (l < lost || (other && l == lost && c == s)) return false; return part_of(s, c); }
static void mark(atomic<u64> *m, u64 i) { u64 b = 1ULL << (i & 63); if (!(m[i >> 6].load(memory_order_relaxed) & b)) m[i >> 6] |= b; }
static bool covered(u64 h, int s, int lost, bool other) {
  u64 low = h & ((1ULL << 38) - 1), p = rowof(h);
  for (int i = 0; i < 16; i++) { u64 x = row[p + i].load(memory_order_acquire); if (!x) return false; if (x >> 26 == low && covers(x, s, lost, other)) { mark(rowmark, p + i); return true; } }
  for (u64 i = (h * 0x9e3779b97f4a7c15ULL) >> 20 & (SP - 1);; i = (i + 1) & (SP - 1)) {
    u64 v = spill[2 * i + 1].load(memory_order_acquire), k = spill[2 * i].load(memory_order_acquire);
    if (!k) return false;
    if (k == h && v && covers(v, s, lost, other)) { mark(spillmark, i); return true; }
  }
}
static void remember(u64 h, int s, int lost, bool marked = false) {
  if (lost > 63) { puts("more than 63 copies lost"); fflush(stdout); _Exit(3); }
  u64 low = h & ((1ULL << 38) - 1), p = rowof(h), val = (u64)(s + 1) << 6 | lost;
  known++;
  for (int i = 0; i < 16; i++) { u64 z = 0; if (!row[p + i].load(memory_order_relaxed) && row[p + i].compare_exchange_strong(z, low << 26 | val)) { if (marked) mark(rowmark, p + i); return; } }
  if (++spilled > (long)(SP / 10 * 9)) { puts("STORE FULL"); fflush(stdout); _Exit(4); }
  for (u64 i = (h * 0x9e3779b97f4a7c15ULL) >> 20 & (SP - 1);; i = (i + 1) & (SP - 1)) { u64 z = 0; if (!spill[2 * i].load(memory_order_relaxed) && spill[2 * i].compare_exchange_strong(z, h)) { spill[2 * i + 1].store(val, memory_order_release); if (marked) mark(spillmark, i); return; } }
}

// ---------- the search ----------
struct Case { int s, v; Runs w; };
static double KEEP = 80; // cells of the word kept, and 4 more for every copy lost
struct Reader { // a pass over known runs; the first run it writes is added to what is pending in the left part
  Runs out; int p, k; bool end = false;
  void one() { if (k == 3) { out.push_back(p + 2); p = 0; k = 1; } else k++; }
  void close() {
    if (k == 3) { p += 4; k = 0; } else if (k == 2) { p += 4; k = -1; } else if (k == 1) { out.push_back(p); p = 1; k = 0; } else { out.push_back(p); end = true; }
  }
};
struct Worker {
  vector<Case> found, middle; // middle: tapes after passes that end inside the word
  int deepest = 0;
  bool record = false;
  unordered_map<u64, int> after;
  unordered_map<int, vector<pair<int, int>>> arrivals; // set -> (set, k)
  unordered_map<int, array<int, 2>> firsts;            // set -> contexts without ones, taken back to the run before; contexts with ones
  int read(int s, int bit) {
    if (s < 0) return -1;
    u64 k = (u64)s << 1 | bit;
    auto it = after.find(k);
    if (it != after.end()) return it->second;
    Set b(W, 0); each(s, [&](int c) { put(b, go(c, bit)); });
    return after[k] = number(b);
  }
  array<int, 2> first(int s) {
    auto it = firsts.find(s);
    if (it != firsts.end()) return it->second;
    Set a(W, 0), b(W, 0);
    each(s, [&](int c) { if (ctx[c][3]) put(b, c); else for (int d : opened[c]) put(a, d); });
    return firsts[s] = {number(a), number(b)};
  }
  const vector<pair<int, int>> &come(int s) { // the next pass that leaves the left part
    auto it = arrivals.find(s);
    if (it != arrivals.end()) return it->second;
    map<int, Set> m;
    each(s, [&](int c) { for (auto &x : arrive[c]) { auto &b = m[x.second]; b.resize(W); put(b, x.first); } });
    auto &o = arrivals[s];
    for (auto &x : m) o.push_back({number(x.second), x.first});
    return o;
  }
  void result(int s, Runs w, int v) {
    while (w.size() > 1 && w.back() == 1) { w.pop_back(); v++; }
    if (record) { found.push_back({s, v, w}); return; }
    deepest = min(deepest, v);
    if (v >= 0) return; // covered by the first case: every allowed tape with n copies
    static thread_local vector<unsigned char> cell; static thread_local Runs at; static thread_local vector<u64> h;
    cell.clear();
    for (int r : w) { cell.insert(cell.end(), r, 1); cell.push_back(0); }
    int L = cell.size();
    at.resize(L + 1); h.resize(L + 1);
    for (int i = 0; i <= L; i++) { at[i] = s; if (i < L) s = read(s, cell[i]); if (s < 0) return; } // no allowed tape
    h[L] = START;
    for (int i = L - 1; i >= 0; i--) { h[i] = add_cell(h[i + 1], cell[i]); __builtin_prefetch(&row[rowof(h[i])]); }
    for (int i = L - 1; i >= 0; i--) if (covered(h[i], at[i], -v, false)) return;
    int i = max(0, L - (int)(KEEP - 4 * v));
    remember(h[i], at[i], -v);
    Runs x(1, 0);
    for (int j = i; j < L; j++) if (cell[j]) x.back()++; else if (j + 1 < L) x.push_back(0);
    found.push_back({at[i], v, x});
  }
  void pass(int s, Runs before, Reader x, const Runs &w, size_t i, int v) { // reads the runs w[i], w[i + 1], ...
    for (; i < w.size() && !x.end; i++) { for (int n = 0; n < w[i]; n++) x.one(); x.close(); }
    if (x.end) x.out.insert(x.out.end(), w.begin() + i, w.end());
    else { x.out.push_back(x.p); if (x.k < 0) v--; }
    before.insert(before.end(), x.out.begin(), x.out.end());
    if (!x.end || record) return result(s, before, v);
    int t = s; // the pass has ended inside the word: the next one follows at once
    for (int r : before) { for (int n = 0; n < r; n++) t = read(t, 1); t = read(t, 0); }
    if (t >= 0) middle.push_back({s, v, before});
  }
  void step(const Case &c) {
    one_pass(c);
    for (long n = 0; !middle.empty(); n++) {
      if (n > 100000) { puts("too many passes in one step"); fflush(stdout); _Exit(3); }
      Case d = middle.back(); middle.pop_back();
      one_pass(d);
    }
  }
  void one_pass(const Case &c) {
    const Runs &w = c.w;
    int j = (int)w.size() - 1;
    while (j >= 1 && w[j]) j--;
    if (j >= 2) return pass(c.s, Runs(w.begin(), w.begin() + j - 1), {{}, w[j - 1] + 2, 0}, w, j + 1, c.v);
    if (j == 1) return pass(c.s, {}, {{}, w[0] + 2, 0}, w, 2, c.v); // the run of the context, w[0] ones longer, comes before the empty run
    int s = c.s;
    if (!w[0]) { // the first run is empty if the context has no ones
      auto f = first(s);
      if (f[0] >= 0) pass(f[0], {}, {{}, 2, 0}, w, 1, c.v);
      s = f[1];
    }
    if (s >= 0) for (auto &a : come(s)) {
      if (w[0] == 0 && a.second == -1) continue; // cannot be: the run read last has ones
      pass(a.first, {}, {{}, 0, a.second}, w, 0, c.v);
    }
  }
  bool obsolete(const Case &c) {
    vector<unsigned char> cell;
    for (int r : c.w) { cell.insert(cell.end(), r, 1); cell.push_back(0); }
    int L = cell.size(), s = c.s;
    Runs at(L + 1);
    for (int i = 0; i <= L; i++) { at[i] = s; if (i < L) s = read(s, cell[i]); }
    u64 h = START;
    for (int i = L - 1; i >= 0; i--) { h = add_cell(h, cell[i]); if (covered(h, at[i], -c.v, i == 0)) return true; }
    return false;
  }
};

struct Waiting { // by copies lost, packed: runs as bytes, then their number (2 bytes), then the set (4 bytes)
  vector<unsigned char> d[64]; long n[64] = {0}, all = 0;
  void add(const Case &c) { auto &v = d[-c.v]; for (int r : c.w) v.push_back(r); int x[2] = {(int)c.w.size(), c.s}; auto *b = (unsigned char *)x; v.insert(v.end(), b, b + 8); n[-c.v]++; all++; }
  bool take(int l, Case &c) { auto &v = d[l]; if (v.empty()) return false; int x[2]; memcpy(x, &v[v.size() - 8], 8); c.s = x[1]; c.v = -l; size_t e = v.size() - 8; c.w.assign(v.begin() + (e - x[0]), v.begin() + e); v.resize(e - x[0]); if (v.capacity() > 1 << 16 && v.size() * 4 < v.capacity()) v.shrink_to_fit(); n[l]--; all--; return true; }
};
static volatile sig_atomic_t stop_ = 0;
static long done_ = 0, skipped_ = 0, before_s = 0; static int deepest_ = 0;
static string dir() { const char *d = getenv("LR_CKPT"); return d ? d : ""; }
// Saved: the waiting cases, and the known cases that have covered another one.  A forgotten case can only make the search repeat work.
static void save(Waiting &q, long secs, const char *note) {
  string d = dir(); if (d.empty()) return;
  FILE *f = popen(("gzip -1 > " + d + "/state.gz.tmp").c_str(), "w");
  auto w = [&](const void *p, size_t n) { fwrite(p, 1, n, f); };
  long head[7] = {770001, NC, nsets, done_, skipped_, secs, deepest_}; w(head, 56);
  w(store_, (size_t)head[2] * W * 8);
  for (int l = 0; l < 64; l++) { long n[2] = {q.n[l], (long)q.d[l].size()}; w(n, 16); w(q.d[l].data(), n[1]); }
  vector<u64> k;
  for (u64 i = 0; i < 1ULL << 24; i++) for (u64 x = rowmark[i]; x; x &= x - 1) { u64 a = i * 64 + __builtin_ctzll(x), e = row[a]; k.push_back(a >> 4 << 38 | e >> 26); k.push_back(e & 0x3ffffff); }
  for (u64 i = 0; i < SP / 64; i++) for (u64 x = spillmark[i]; x; x &= x - 1) { u64 a = i * 64 + __builtin_ctzll(x); k.push_back(spill[2 * a]); k.push_back(spill[2 * a + 1]); }
  long n = k.size(); w(&n, 8); w(k.data(), n * 8);
  if (pclose(f)) { puts("checkpoint failed"); return; }
  FILE *p = fopen((d + "/PROGRESS.tmp").c_str(), "w"); fprintf(p, "%s\n", note); fclose(p); rename((d + "/PROGRESS.tmp").c_str(), (d + "/PROGRESS").c_str());
  rename((d + "/state.gz.tmp").c_str(), (d + "/state.gz").c_str());
}
static bool load(Waiting &q) {
  string d = dir(); if (d.empty() || access((d + "/state.gz").c_str(), R_OK)) return false;
  FILE *f = popen(("gzip -dc " + d + "/state.gz").c_str(), "r");
  auto r = [&](void *p, size_t n) { if (n && fread(p, 1, n, f) != n) { puts("bad checkpoint"); fflush(stdout); _Exit(5); } };
  long head[7]; r(head, 56); if (head[0] != 770001 || head[1] != NC) { puts("bad checkpoint"); fflush(stdout); _Exit(5); }
  done_ = head[3]; skipped_ = head[4]; before_s = head[5]; deepest_ = head[6];
  vector<int> id(head[2]); for (auto &x : id) { Set b(W); r(b.data(), W * 8); x = number(b); }
  for (int l = 0; l < 64; l++) { long n[2]; r(n, 16); Waiting t; t.d[l].resize(n[1]); r(t.d[l].data(), n[1]); t.n[l] = n[0]; Case c; while (t.take(l, c)) { c.s = id[c.s]; q.add(c); u64 h = START; for (int i = (int)c.w.size() - 1; i >= 0; i--) { h = add_cell(h, 0); for (int j = 0; j < c.w[i]; j++) h = add_cell(h, 1); } remember(h, c.s, l); } }
  long n; r(&n, 8); vector<u64> k(n); r(k.data(), n * 8);
  for (long i = 0; i < n; i += 2) remember(k[i], id[(k[i + 1] >> 6 & 0xfffff) - 1], k[i + 1] & 63, true);
  pclose(f); return true;
}
static int everything() { Set b(W, 0); for (int i = 0; i < NC; i++) put(b, i); return number(b); }
static char **arguments;
static void on_term(int) { stop_ = 1; }
static void close_(int log2, int threads, double seconds) {
  signal(SIGTERM, on_term);
  SP = 1ULL << log2;
  row = (atomic<u64> *)zeros(8ULL << 30); rowmark = (atomic<u64> *)zeros(1ULL << 27);
  spill = (atomic<u64> *)zeros(16 * SP); spillmark = (atomic<u64> *)zeros(SP / 8);
  Waiting q;
  int all = everything();
  remember(add_cell(START, 0), all, 0);
  if (!load(q)) q.add({all, 0, {0}});
  vector<Worker> ws(threads);
  auto t0 = chrono::steady_clock::now();
  auto time = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  double say = 5, ck = 300;
  while (q.all) {
    if (spilled > (long)(SP / 10 * 8) && !dir().empty()) { save(q, before_s + time(), ("starts again with a smaller store after " + to_string(done_) + " cases followed").c_str()); puts("store nearly full: saved, starting again"); fflush(stdout); execv("/proc/self/exe", arguments); _Exit(6); }
    if (stop_ || time() > seconds) { save(q, before_s + time(), ("stopped after " + to_string(done_) + " cases followed").c_str()); puts("STOPPED: not closed"); fflush(stdout); _Exit(10); }
    vector<Case> cur; Case c;
    for (int l = 63; l >= 0 && cur.size() < 200000; l--) while (cur.size() < 200000 && q.take(l, c)) cur.push_back(c);
    atomic<size_t> at{0}; atomic<long> sk{0}; vector<thread> th;
    for (auto &w : ws) th.emplace_back([&] { long s = 0; for (size_t i; (i = at.fetch_add(64)) < cur.size();) for (size_t j = i; j < min(cur.size(), i + 64); j++) if (w.obsolete(cur[j])) s++; else w.step(cur[j]); sk += s; });
    for (auto &x : th) x.join();
    skipped_ += sk; done_ += (long)cur.size() - sk;
    for (auto &w : ws) { for (auto &x : w.found) q.add(x); w.found.clear(); deepest_ = min(deepest_, w.deepest); }
    if (time() > say || !q.all) {
      say = time() + min(60.0, 5 + time() / 4);
      char b[1200]; int k = snprintf(b, 300, "%lds: known %ld, waiting %ld, followed %ld, skipped %ld, deepest %d, sets %d, spilled %ld | waiting by copies lost:", before_s + (long)time(), (long)known, q.all, done_, skipped_, -deepest_, (int)nsets, (long)spilled);
      for (int l = 1; l < 64; l++) if (q.n[l]) k += snprintf(b + k, 1200 - k, " %d:%ld", l, q.n[l]);
      puts(b); fflush(stdout);
      if (time() > ck) { ck = time() + 480; save(q, before_s + time(), b); }
    }
  }
  char b[200]; snprintf(b, 200, "CLOSED: %ld cases followed, no allowed tape loses more than %d copies, %ld s", done_, -deepest_, before_s + (long)time());
  save(q, before_s + time(), b); puts(b); fflush(stdout);
}

// ---------- tests ----------
static void model(long steps) { // raw machine against pass_on: the whole tape at every turn
  const char *T = "1RB1LD0LC0RA1RA1LC1RE0LC---1RF0RD0RB";
  vector<unsigned char> t(400000); long h = 200000, lo = h, hi = h; int s = 0;
  Runs m; long tail = 0, turns = 0, bad = 0, passes = 0; bool on = false;
  for (long n = 0; n < steps; n++) {
    if (s == 1 && h > hi && n > 100000) {
      long a = lo; while (!t[a]) a++;
      Runs r(3, 0); int x = 0;
      for (long i = a; i < h; i++) if (t[i]) x++; else { r.push_back(x); x = 0; }
      r.push_back(x);
      long k = 0; while (r.back() == 1) { r.pop_back(); k++; }
      if (!on) { m = r; tail = k; on = true; }
      else { // passes until one reaches the right end
        for (;;) { Runs b = m; int j = (int)m.size() - 1; while (m[j]) j--; Pass p{m[j - 1] + 2, 0}; bool end = false; for (size_t i = j + 1; i < m.size() && !end; i++) end = read_run(p, m[i], [](int) {}); bool tailend = !end && p.e; if (!pass_on(m, tail)) { puts("the model stops"); return; } passes++; if (!end && !tailend) break; }
        turns++; if (m != r || tail != k) { bad++; if (bad < 4) printf("differs at step %ld: tail %ld model %ld, runs %zu model %zu\n", n, k, tail, r.size(), m.size()); m = r; tail = k; }
      }
    }
    lo = min(lo, h); hi = max(hi, h);
    const char *x = T + 3 * (2 * s + t[h]);
    t[h] = x[0] == '1'; h += x[1] == 'R' ? 1 : -1; s = x[2] - 'A';
  }
  printf("%ld turns to step %ld, %ld passes: %ld tapes differ\n", turns, steps, passes, bad);
}
static void rule() { // the rule for a pass against the machine: all tapes q 0 r1 r2 r3, then 12 copies, runs up to 23, 23, 22 and 4 (two empty runs never meet)
  const char *T = "1RB1LD0LC0RA1RA1LC1RE0LC---1RF0RD0RB";
  long tapes = 0, passes = 0, bad = 0;
  for (int q = 1; q <= 23; q++) for (int a = 1; a <= 23; a++) for (int b = 1; b <= 22; b++) for (int c = 1; c <= 4; c++) {
    Runs m;
    for (int i = 0; i < 12; i++) m.insert(m.end(), {6, 6, 0}); // empty runs further left, for the next passes
    m.insert(m.end(), {6, q, 0, a, b, c});
    long tail = 12;
    while (m.back() == 1) { m.pop_back(); tail++; }
    vector<unsigned char> t(20, 0);
    size_t first = t.size();
    for (int r : m) { t.insert(t.end(), r, 1); t.push_back(0); }
    for (int i = 0; i < tail; i++) { t.push_back(1); t.push_back(0); }
    t.pop_back(); // B stands on the blank behind the last 1
    long h = t.size(), n = 0; int s = 1;
    tapes++;
    size_t end = h; t.resize(h + 40, 0);
    do { const char *x = T + 3 * (2 * s + t[h]); t[h] = x[0] == '1'; h += x[1] == 'R' ? 1 : -1; s = x[2] - 'A'; if ((size_t)h > end) { if (s == 1) break; end = h; } } while (++n < 1000000 && h > (long)first);
    for (;;) { // passes of the model until one reaches the right end
      int j = (int)m.size() - 1; while (m[j]) j--;
      Pass p{m[j - 1] + 2, 0}; bool e = false;
      for (size_t i = j + 1; i < m.size() && !e; i++) e = read_run(p, m[i], [](int) {});
      bool taken = !e && p.e;
      if (!pass_on(m, tail)) { bad++; break; }
      passes++;
      if (!e && !taken) break;
    }
    Runs r; int x = 0; long k = 0;
    for (long i = first; i < h; i++) if (t[i]) x++; else { r.push_back(x); x = 0; }
    r.push_back(x);
    while (r.back() == 1) { r.pop_back(); k++; }
    if (r != m || k != tail) { if (++bad < 4) { printf("differs: q %d, runs %d %d %d; machine", q, a, b, c); for (int y : r) printf(" %d", y); printf(" tail %ld; model", k); for (int y : m) printf(" %d", y); printf(" tail %ld\n", tail); } }
  }
  printf("%ld tapes, %ld passes, %ld differ from the machine\n", tapes, passes, bad);
}
static void test(double seconds) { // random allowed tapes, cut at a random cell; the search must list what the passes do
  mt19937 g(5); auto t0 = chrono::steady_clock::now(); Worker w; w.record = true; long n = 0, miss = 0, left = 0; map<int, long> ch;
  auto at = [&](const Runs &t, size_t i, int len) { return find_ctx({t[i - 3], t[i - 2], t[i - 1], len}); }; // context inside run i
  auto allowed = [&](const Runs &t) { for (size_t i = 3; i < t.size() + 3; i++) { auto r = [&](size_t j) { return j < t.size() ? t[j] : 1; }; int c = find_ctx({r(i - 3), r(i - 2), r(i - 1), r(i)}); if (c < 0 || next_[c][0] < 0) return false; } return true; };
  while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < seconds) {
    int c; do c = g() % NC; while (ctx[c][3]);
    Runs t = {ctx[c][0], ctx[c][1], ctx[c][2]};
    for (int i = 0; i < 60; i++) { Runs o; int d = c; for (int r = 0; d >= 0; r++, d = go(d, 1)) if (go(d, 0) >= 0) o.push_back(r); if (o.empty()) break; int r = o[0] == 0 && g() % 4 == 0 ? 0 : o[g() % o.size()]; t.push_back(r); c = go(ones(c, r), 0); }
    while (t.size() > 4 && t.back() == 1) t.pop_back();
    if (t.size() < 40 || !allowed(t)) continue;
    size_t cut = t.size() - 1 - g() % 12; int len = g() % (t[cut] + 1);
    Set b(W, 0); put(b, at(t, cut, len));
    Case y{number(b), -9, Runs(t.begin() + cut, t.end())}; y.w[0] -= len;
    w.found.clear(); w.step(y);
    long tail = 50; Runs m = t; bool out = false, listed = false;
    for (int k = 0; k < 200 && !listed && !out; k++) { // the search goes on while passes end inside the left part
      if (!pass_on(m, tail) || m.size() < 10) { out = true; break; }
      if (!allowed(m)) { out = true; break; }
      for (auto &r : w.found) {
        long d = tail - 50 - (r.v + 9);
        Runs z = m; if (d < 0 || d > 40) continue; z.insert(z.end(), d, 1);
        size_t e = z.size() - r.w.size();
        if (z[e] < r.w[0] || !equal(r.w.begin() + 1, r.w.end(), z.begin() + e + 1)) continue;
        int x = at(z, e, z[e] - r.w[0]);
        if (x >= 0 && members(r.s)[x >> 6] >> (x & 63) & 1) { listed = true; ch[r.v + 9]++; break; }
      }
    }
    if (!listed && out) { left++; continue; }
    n++; if (!listed) { miss++; if (miss < 5) { printf("missing: "); for (size_t i = t.size() - 20; i < t.size(); i++) printf("%d%s", t[i], i == cut ? "* " : " "); printf("(%d)\n", len); } }
  }
  printf("%ld steps on random tapes, %ld not listed (%ld more left the allowed tapes); change of the tail:", n, miss, left); for (auto &x : ch) printf(" %+d:%ld", x.first, x.second); puts("");
}

int main(int argc, char **argv) {
  string m = argc > 1 ? argv[1] : "";
  arguments = argv;
  if (m == "model" && argc > 2) { model((long)atof(argv[2])); return 0; }
  if (m == "rule") { rule(); return 0; }
  if (m == "list" && argc > 2) { contexts(argv[2], 32); closed_list(); return 0; }
  if ((m != "close" || argc < 7) && (m != "test" || argc < 4)) { puts("usage: runs_fall close PIECES LIMIT KEEP LOG2SPILL THREADS [SECONDS] | list PIECES | rule | model STEPS | test PIECES SECONDS"); return 1; }
  contexts(argv[2], m == "close" ? atoi(argv[3]) : 32);
  store_ = (u64 *)mmap(nullptr, (size_t)MAXS * W * 8, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  relation();
  fflush(stdout);
  if (m == "test") test(atof(argv[3]));
  else { KEEP = atof(argv[4]); close_(atoi(argv[5]), atoi(argv[6]), argc > 7 ? atof(argv[7]) : 1e9); }
  fflush(stdout);
  _Exit(0);
}
