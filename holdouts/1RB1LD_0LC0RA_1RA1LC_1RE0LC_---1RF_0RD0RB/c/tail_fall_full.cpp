// First complete search for the largest loss of the tail of 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB: c/tail_fall.cpp with a store for a
// billion cases, checkpoints, and the deepest cases first.  Closed on 26 December 2026: 1,213,491,128 cases followed, 47 copies.
// The result of this folder rests on c/runs_fall.cpp, which was written from scratch: this program also tests tapes against the list of
// pieces in the middle of a pass, and it is not shown that no real tape is dropped there.
//
//   g++ -O3 -march=native -std=c++17 -pthread -o tail_fall_full c/tail_fall_full.cpp
//   PIECES=list LR_CKPT=dir ./tail_fall_full close 22 SECONDS LOG2SPILL THREADS [KEEP PER_COPY [BATCH]]
//     LOG2SPILL  size of the second table, for rows of the main one that are full (27 for the whole search; 12 GB in all)
//     The run used the 5,325 pieces common to `tagged_pieces close N H` for N H = 4 3, 5 2, 5 3, 6 2 and 7 2.  If the store fills up, stop it
//     with SIGTERM and start it again: only cases that have covered another one are kept.
//
// 1. Pieces.  A piece is four neighbouring runs of ones (0 for an empty run).  `pieces` starts from those of the machine's own
//    tape at step 10^6, continued by blank tape on the left and by the tail on the right, and adds what a pass can write until
//    nothing is new: 14,521 pieces, no run above 21.  A context is the last three whole runs and the length of the run that is
//    being read.
// 2. Table.  The head walks left in state C into a part of the tape that is known only by its context, and by the cell to the
//    right of it.  The table lists the state in which it comes back and the context it leaves.  Two moves are taken as one: a
//    return in A before a 1 goes straight back in, and a return in D before a 1 refills the last two cells and goes on in B.
//    An earlier version tested the tape in the middle of that second move, when 00 stands there for two steps, found it not
//    allowed and dropped it.  Its results (closed for every limit) were wrong; `test` finds the missing returns at once.
// 3. Cases.  A case is (set of contexts, word y, level v): any allowed tape with such a context, then y, then n + v copies of 10.
//    One step runs from the head at the right end of y to the next time it stands at the right end of the tape.  A new case is
//    dropped if a known one covers it: its word is an end of the new word, it has all contexts of the new one there, and
//    its level is not higher.  The empty word with all contexts at level 0 is known from the start.  If no case is left, no
//    allowed tape loses more than the deepest level.
#include <atomic>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <sys/mman.h>
#include <unistd.h>
#include <csignal>
using namespace std;
typedef unsigned long long u64;
typedef vector<u64> Bits;

// ---------- the machine ----------
static const char *TABLE = "1RB1LD0LC0RA1RA1LC1RE0LC---1RF0RD0RB";
enum { A, B, C, D, E, F, REFILL }; // REFILL: "back in D before a 1", taken as one move
static int wr[12], mv[12], to[12];
static void read_table() {
  for (int i = 0; i < 12; i++) {
    const char *x = TABLE + 3 * i;
    wr[i] = x[0] == '1'; mv[i] = x[1] == 'R' ? 1 : -1; to[i] = x[2] == '-' ? -1 : x[2] - 'A';
  }
}

// ---------- 1. pieces ----------
static const int RUNS = 4; // runs in a piece
static const u64 WINDOW = (1ULL << (6 * (RUNS - 1))) - 1;
static u64 shift(u64 w, int r) { return ((w << 6) | (r + 1)) & WINDOW; }

static vector<int> machine_runs(long steps) { // the runs of the machine's tape when B next stands at the right end
  vector<unsigned char> t(400000);
  long h = 200000, lo = h, hi = h;
  int s = A;
  for (long n = 0;; n++) {
    int k = 2 * s + t[h];
    if (n >= steps && s == B && h > hi) break;
    lo = min(lo, h); hi = max(hi, h);
    t[h] = wr[k]; h += mv[k]; s = to[k];
  }
  while (!t[lo]) lo++;
  vector<int> r(8, 0);
  int x = 0;
  for (long i = lo; i < h; i++) if (t[i]) x++; else { r.push_back(x); x = 0; }
  r.push_back(x);
  r.insert(r.end(), 8, 1);
  return r;
}

// All allowed pieces.  A pass that has read the runs `in` (last three) and written `out` waits for the next run.
static set<pair<u64, int>> pieces(const vector<int> &tape) {
  struct Pass { u64 in, out; int p, mode, e, left; }; // mode 0 before, 3 at the empty run, 1 reading, 2 behind the pass
  map<u64, vector<int>> next;
  map<u64, vector<Pass>> waiting;
  set<array<u64, 3>> seen;
  set<pair<u64, int>> all;
  deque<pair<u64, int>> fresh;
  vector<pair<Pass, int>> todo;
  auto piece = [&](u64 w, int r) { if (all.insert({w, r}).second) { next[w].push_back(r); fresh.push_back({w, r}); } };
  auto node = [&](const Pass &x) {
    if (!seen.insert({x.in, x.out, (u64)(x.p << 8 | x.mode << 6 | x.e << 5 | x.left)}).second) return;
    waiting[x.in].push_back(x);
    for (int r : next[x.in]) todo.push_back({x, r});
  };
  auto read = [&](Pass x, int r) {
    u64 in = shift(x.in, r);
    auto write = [&](int y) { piece(x.out, y); x.out = shift(x.out, y); };
    x.in = in;
    if (x.mode == 0) { x.mode = 3; x.p = r; node(x); return; }
    if (x.mode == 3) { if (r == 0) { x.mode = 1; x.p += 2; x.e = 0; node(x); } return; }
    if (x.mode == 2) { write(r); if (--x.left > 0) node(x); return; }
    if (r == 0) return; // a pass starts at the last empty run, so it meets none
    int k = r - x.e, p = x.p, e = 0;
    bool end = false;
    while (k > 3) { write(p + 2); p = 0; k -= 3; }
    if (k == 3) p += 4;
    else if (k == 2) { p += 4; e = 1; }
    else if (k == 1) { write(p); p = 1; }
    else { if (p == 0) return; write(p); end = true; }
    if (end) { x.mode = 2; x.p = x.e = 0; x.left = RUNS - 1; } else { x.p = p; x.e = e; }
    node(x);
  };
  u64 w = 0;
  for (size_t i = 0; i < tape.size(); i++) { if ((int)i >= RUNS - 1) piece(w, tape[i]); w = shift(w, tape[i]); }
  while (!fresh.empty() || !todo.empty()) {
    if (!todo.empty()) { auto t = todo.back(); todo.pop_back(); read(t.first, t.second); continue; }
    auto g = fresh.front(); fresh.pop_front();
    if (!seen.count({g.first, g.first, 0})) node({g.first, g.first, 0, 0, 0, 0});
    vector<Pass> ws = waiting[g.first];
    for (auto &x : ws) read(x, g.second);
  }
  return all;
}

// ---------- contexts ----------
static int NC;                         // number of contexts
static vector<u64> name;               // window << 6 | cells of the current run + 1
static vector<array<int, 2>> go;       // context after one more cell, -1 if not allowed
static vector<vector<int>> before[2];  // before[cell][context]
static void contexts(const set<pair<u64, int>> &ps) {
  map<u64, int> longest;
  for (auto &p : ps) { auto &m = longest[p.first]; m = max(m, p.second); }
  unordered_map<u64, int> id;
  for (auto &a : longest) for (int i = 0; i <= a.second; i++) { id[a.first << 6 | (i + 1)] = name.size(); name.push_back(a.first << 6 | (i + 1)); }
  NC = name.size();
  go.assign(NC, {-1, -1});
  for (int a = 0; a < 2; a++) before[a].resize(NC);
  for (int i = 0; i < NC; i++) {
    u64 w = name[i] >> 6;
    int r = (int)(name[i] & 63) - 1;
    auto f = id.find(name[i] + 1);
    if (f != id.end()) go[i][1] = f->second;
    if (ps.count({w, r})) { f = id.find(shift(w, r) << 6 | 1); if (f != id.end()) go[i][0] = f->second; }
    for (int a = 0; a < 2; a++) if (go[i][a] >= 0) before[a][go[i][a]].push_back(i);
  }
}

// ---------- 2. table ----------
static const int ST = 1000000;            // a return is state * ST + context
static vector<set<int>> back;             // back[2 * context + cell to the right]
static vector<char> wanted;
static long dropped = 0, table_halts = 0; // returns that leave a tape that is not allowed; halts inside
struct Local { int ctx; string u; int h, q; bool operator<(const Local &o) const { return tie(ctx, u, h, q) < tie(o.ctx, o.u, o.h, o.q); } };

static set<int> returns(int key, vector<vector<int>> &users, deque<int> &work, vector<char> &queued) {
  int k = key / 2, right = key & 1;
  set<int> out;
  set<Local> seen;
  vector<Local> st;
  auto push = [&](const Local &c) { if (seen.insert(c).second) st.push_back(c); };
  for (int a = 0; a < 2; a++) for (int i : before[a][k]) push({i, string(1, '0' + a), 0, C});
  while (!st.empty()) {
    Local c = st.back(); st.pop_back();
    for (;;) {
      if (c.h == (int)c.u.size()) { // at the right edge
        if (!right && c.q == B) { c.h--; c.q = C; }     // B reads the 0 and goes back in
        else if (right && c.q == A) { c.h--; c.q = D; } // A reads the 1 and goes back in
        else {
          if (right && c.q == D) { c.u.back() = '1'; c.q = REFILL; }
          int j = c.ctx;
          for (char x : c.u) if (j >= 0) j = go[j][x - '0'];
          if (j < 0) dropped++; else out.insert(c.q * ST + j);
          break;
        }
      }
      int t = 2 * c.q + (c.u[c.h] - '0');
      if (to[t] < 0) { table_halts++; break; }
      c.u[c.h] = '0' + wr[t]; c.h += mv[t]; c.q = to[t];
      if (c.h >= 0) continue;
      if (c.q == C) { // further into the unknown part
        int sub = 2 * c.ctx + (c.u[0] - '0');
        if (!wanted[sub]) { wanted[sub] = queued[sub] = 1; work.push_back(sub); }
        users[sub].push_back(key);
        vector<int> rs(back[sub].begin(), back[sub].end());
        for (int x : rs) { int q = x / ST; push(q == REFILL ? Local{x % ST, c.u, 1, B} : Local{x % ST, c.u, 0, q}); }
      } else for (int b = 0; b < 2; b++) for (int i : before[b][c.ctx]) push({i, string(1, '0' + b) + c.u, 0, c.q});
      break;
    }
  }
  return out;
}
static void build_table() {
  back.assign(2 * NC, {}); wanted.assign(2 * NC, 0);
  vector<vector<int>> users(2 * NC);
  vector<char> queued(2 * NC, 0);
  deque<int> work;
  for (int k = 0; k < 2 * NC; k++) if (go[k / 2][k & 1] >= 0) { wanted[k] = queued[k] = 1; work.push_back(k); }
  while (!work.empty()) {
    int k = work.front(); work.pop_front(); queued[k] = 0;
    auto r = returns(k, users, work, queued);
    if (r.size() == back[k].size()) continue;
    back[k] = r;
    for (int u : users[k]) if (!queued[u]) { queued[u] = 1; work.push_back(u); }
    users[k].clear();
  }
  dropped = table_halts = 0;
  size_t n = 0;
  for (int k = 0; k < 2 * NC; k++) if (wanted[k]) { returns(k, users, work, queued); n += back[k].size(); }
  printf("%d contexts, %zu returns in the table; %ld returns not allowed, %ld halts\n", NC, n, dropped, table_halts);
}

// ---------- sets of contexts, one number each ----------
struct HashBits { size_t operator()(const Bits &b) const { u64 h = 1; for (u64 x : b) { h = (h ^ x) * 0x9e3779b97f4a7c15ULL; h ^= h >> 31; } return h; } };
static const int MAX_SETS = 1 << 20;
static Bits *sets[MAX_SETS];
static atomic<int> set_count{0};
static unordered_map<Bits, int, HashBits> set_id[64];
static mutex set_lock[64];
static int number(const Bits &b) { // -1 for the empty set
  if (all_of(b.begin(), b.end(), [](u64 x) { return !x; })) return -1;
  size_t h = HashBits()(b);
  int z = h >> 58;
  lock_guard<mutex> g(set_lock[z]);
  auto it = set_id[z].find(b);
  if (it != set_id[z].end()) return it->second;
  int n = set_count++;
  if (n >= MAX_SETS) { puts("too many sets"); _Exit(3); }
  sets[n] = new Bits(b);
  set_id[z].emplace(b, n);
  return n;
}
static void put(Bits &b, int i) { b[i >> 6] |= 1ULL << (i & 63); }
template <class G> static void each(const Bits &b, G g) { for (size_t w = 0; w < b.size(); w++) for (u64 x = b[w]; x; x &= x - 1) g((int)(w * 64 + __builtin_ctzll(x))); }
static bool subset(const Bits &a, const Bits &b) { for (size_t i = 0; i < a.size(); i++) if (a[i] & ~b[i]) return false; return true; }

// ---------- the store of cases ----------
static const int CELLS = 895; // longest word kept
struct Case { u64 bits[(CELLS + 1) / 64]; int ctx; short n, v; bool at(int i) const { return bits[i >> 6] >> (i & 63) & 1; } }; // cell i from the tail
static atomic<u64> cases{0}, spilled{0};
static const u64 EMPTY = 77;
static u64 mix(u64 h, int c) { h ^= c ? 0x9e3779b97f4a7c15ULL : 0xc2b2ae3d27d4eb4fULL; h *= 0xff51afd7ed558ccdULL; h ^= h >> 32; return h ? h : 1; }
// 2^BB buckets of 16 entries of 8 bytes: 38 bits of the hash (the other 26 choose the bucket), context set + 1 (20 bits), copies lost (6 bits).
// The whole 64-bit hash is compared.  Entries that find their bucket full go to a second table with the whole hash.
static const int BB = 26;
static atomic<u64> *bucket; static u64 SPILL;
static atomic<u64> *used_main, *used_spill; // one bit an entry: it has covered a case at least once
static void mark(atomic<u64> *m, u64 i) { u64 b = 1ULL << (i & 63); if (!(m[i >> 6].load(memory_order_relaxed) & b)) m[i >> 6].fetch_or(b); }
static atomic<u64> *spill_key; static atomic<unsigned> *spill_val;
static u64 spread(u64 h) { return h * 0x9e3779b97f4a7c15ULL; } // one to one
static u64 unspread(u64 z) { u64 a = 0x9e3779b97f4a7c15ULL, x = a; for (int i = 0; i < 6; i++) x *= 2 - a * x; return z * x; }
static u64 place(u64 h) { return (spread(h) >> (64 - BB)) << 4; }
static bool covers(int c, int w, int ctx, int v, bool self) { if (w > v || (self && c == ctx && w == v)) return false; return c == ctx || subset(*sets[ctx], *sets[c]); }
static bool covered(u64 h, int ctx, int v, bool self = false) {
  u64 z = spread(h), rem = z & ((1ULL << (64 - BB)) - 1), p = (z >> (64 - BB)) << 4;
  for (int i = 0; i < 16; i++) {
    u64 e = bucket[p + i].load(memory_order_acquire);
    if (!e) return false;
    if (e >> 26 == rem && covers((int)(e >> 6 & 0xfffff) - 1, -(int)(e & 63), ctx, v, self)) { mark(used_main, p + i); return true; }
  }
  for (u64 i = z >> 7 & (SPILL - 1);; i = (i + 1) & (SPILL - 1)) {
    u64 k = spill_key[i].load(memory_order_acquire);
    if (!k) return false;
    if (k != h) continue;
    unsigned d = spill_val[i].load(memory_order_acquire);
    if (d && covers((int)(d >> 6 & 0xfffff) - 1, -(int)(d & 63), ctx, v, self)) { mark(used_spill, i); return true; }
  }
}
static void remember(u64 h, int ctx, int v, bool used = false) {
  if (v < -63) { puts("more than 63 copies lost"); fflush(stdout); _Exit(3); }
  if (ctx + 1 >= 1 << 20) { puts("too many sets"); fflush(stdout); _Exit(3); }
  u64 z = spread(h), rem = z & ((1ULL << (64 - BB)) - 1), p = (z >> (64 - BB)) << 4;
  unsigned d = (unsigned)(ctx + 1) << 6 | (unsigned)(-v);
  cases++;
  for (int i = 0; i < 16; i++) { u64 none = 0; if (!bucket[p + i].load(memory_order_relaxed) && bucket[p + i].compare_exchange_strong(none, rem << 26 | d)) { if (used) mark(used_main, p + i); return; } }
  if (++spilled > SPILL / 20 * 17) { puts("STORE FULL"); fflush(stdout); _Exit(4); }
  for (u64 i = z >> 7 & (SPILL - 1);; i = (i + 1) & (SPILL - 1)) {
    u64 none = 0;
    if (spill_key[i].load(memory_order_relaxed) || !spill_key[i].compare_exchange_strong(none, h)) continue;
    spill_val[i].store(d, memory_order_release);
    if (used) mark(used_spill, i);
    return;
  }
}

// ---------- 3. one step of a case ----------
struct Worker {
  double keep = 60, per_copy = 4;
  unordered_map<u64, array<int, 7>> back_memo;
  unordered_map<u64, int> read_memo, undo_memo;
  vector<Case> found;
  int deepest = 0;
  long stuck = 0;
  struct Result { vector<unsigned char> w; int ctx, v; };
  vector<Result> *record = nullptr; // for `test`

  array<int, 7> &come_back(int s, int right) {
    auto it = back_memo.find((u64)s * 2 + right);
    if (it != back_memo.end()) return it->second;
    vector<Bits> o(7, Bits(sets[s]->size(), 0));
    each(*sets[s], [&](int i) { for (int x : back[2 * i + right]) put(o[x / ST], x % ST); });
    array<int, 7> r;
    for (int q = 0; q < 7; q++) r[q] = number(o[q]);
    return back_memo[(u64)s * 2 + right] = r;
  }
  int read(int s, int cell) {
    auto it = read_memo.find((u64)s * 2 + cell);
    if (it != read_memo.end()) return it->second;
    Bits o(sets[s]->size(), 0);
    each(*sets[s], [&](int i) { if (go[i][cell] >= 0) put(o, go[i][cell]); });
    return read_memo[(u64)s * 2 + cell] = number(o);
  }
  int undo(int s, int cell) {
    auto it = undo_memo.find((u64)s * 2 + cell);
    if (it != undo_memo.end()) return it->second;
    Bits o(sets[s]->size(), 0);
    each(*sets[s], [&](int i) { for (int j : before[cell][i]) put(o, j); });
    return undo_memo[(u64)s * 2 + cell] = number(o);
  }

  void result(vector<unsigned char> &w, int ctx, int v) { // allowed tape in ctx, then w, then n + v copies
    if (record) { record->push_back({w, ctx, v}); return; }
    deepest = min(deepest, v);
    if (v >= 0) return;
    int L = w.size();
    static thread_local vector<int> at; // contexts before the last k cells of w
    static thread_local vector<u64> h;
    at.assign(L + 1, -1); h.assign(L + 1, EMPTY);
    at[L] = ctx;
    for (int i = 0; i < L; i++) { ctx = ctx < 0 ? -1 : read(ctx, w[i]); at[L - i - 1] = ctx; }
    if (ctx < 0) return; // w cannot stand there on an allowed tape
    Case o;
    memset(&o, 0, sizeof o);
    int n = min({(int)(keep - per_copy * v), L, CELLS});
    for (int k = 1; k <= L; k++) { if (k <= n && w[L - k]) o.bits[(k - 1) >> 6] |= 1ULL << ((k - 1) & 63); h[k] = mix(h[k - 1], w[L - k]); __builtin_prefetch(&bucket[place(h[k])]); }
    for (int k = 0; k <= L; k++) if (covered(h[k], at[k], v)) return;
    o.ctx = at[n]; o.n = n; o.v = v;
    remember(h[n], o.ctx, v);
    found.push_back(o);
  }

  struct Run { vector<unsigned char> t; int ctx, q, h, used; };
  void enter(vector<Run> &st, const vector<unsigned char> &t, int ctx, int used) { // C goes left out of t
    auto g = come_back(ctx, t[0]);
    for (int q = 0; q < 7; q++) if (g[q] >= 0) st.push_back({t, g[q], q == REFILL ? (int)B : q, q == REFILL ? 1 : 0, used});
  }
  void step(const Case &y) {
    vector<unsigned char> t0(y.n);
    bool gap = false;
    for (int i = 0; i < y.n; i++) { t0[i] = y.at(y.n - 1 - i); if (i && !t0[i] && !t0[i - 1]) gap = true; }
    vector<Run> st;
    if (gap) st.push_back({t0, y.ctx, C, y.n - 1, 0});
    else if (y.n) enter(st, t0, y.ctx, 0); // C crosses a word without 00 and leaves it as it was
    else enter(st, {1, 0}, y.ctx, 1);
    for (int count = 0; !st.empty(); count++) {
      if (count > 3000) { stuck++; return; }
      Run c = st.back(); st.pop_back();
      auto &t = c.t;
      int h = c.h, q = c.q;
      for (long n = 0;; n++) {
        if (n > 3000000 || c.used > 200) { stuck++; break; }
        if (h == (int)t.size()) {
          if (q == B) { // B runs over (10)^k, leaves (01)^k, writes 0 at the right end: t 0 (10)^k
            t.push_back(0);
            int more = 0;
            while (t.size() >= 2 && t[t.size() - 2] && !t.back()) { t.resize(t.size() - 2); more++; }
            result(t, c.ctx, y.v - c.used + more);
            break;
          }
          t.push_back(1); t.push_back(0); c.used++;
        }
        int k = 2 * q + t[h];
        if (to[k] < 0) { stuck++; break; }
        t[h] = wr[k]; h += mv[k]; q = to[k];
        if (h >= 0) continue;
        if (q == C) enter(st, t, c.ctx, c.used);
        else for (int b = 0; b < 2; b++) {
          int s = undo(c.ctx, b);
          if (s < 0) continue;
          auto u = t;
          u.insert(u.begin(), b);
          st.push_back({u, s, q, 0, c.used});
        }
        break;
      }
    }
  }
};

static int all_contexts() { Bits a((NC + 63) / 64, 0); for (int i = 0; i < NC; i++) put(a, i); return number(a); }


// pool: cases waiting, by level, packed
struct Pool { vector<u64> d[128]; size_t n[128] = {0}; size_t total = 0;
  void add(const Case &c) { auto &v = d[-c.v]; int w = (c.n + 63) / 64; for (int i = 0; i < w; i++) v.push_back(c.bits[i]); v.push_back((u64)(unsigned)c.ctx << 16 | (unsigned)c.n); n[-c.v]++; total++; }
  bool take(int l, Case &c) { auto &v = d[l]; if (v.empty()) return false; memset(&c, 0, sizeof c); u64 m = v.back(); v.pop_back(); c.n = m & 0xffff; c.ctx = m >> 16; c.v = -l; int w = (c.n + 63) / 64; for (int i = w - 1; i >= 0; i--) { c.bits[i] = v.back(); v.pop_back(); } n[l]--; total--; if (v.capacity() > 4096 && v.size() * 4 < v.capacity()) v.shrink_to_fit(); return true; }
};
static bool obsolete(Worker &w, const Case &c) {
  vector<int> at(c.n + 1, -1); int x = c.ctx; at[c.n] = x;
  for (int i = c.n - 1; i >= 0; i--) { x = x < 0 ? -1 : w.read(x, c.at(i)); at[i] = x; }
  u64 h = EMPTY;
  for (int k = 0; k <= c.n; k++) { if (k) h = mix(h, c.at(k - 1)); if (covered(h, at[k], c.v, k == c.n)) return true; }
  return false;
}
static volatile sig_atomic_t asked_to_stop = 0;
static void on_term(int) { asked_to_stop = 1; }
static size_t BATCH = 200000;
static void *big(size_t bytes) { void *p = mmap(nullptr, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (p == MAP_FAILED) { puts("no memory"); _Exit(1); } madvise(p, bytes, MADV_HUGEPAGE); return p; }
struct Totals { long done = 0, skipped = 0, seconds = 0, before = 0; int deepest = 0; };
static string ckdir() { const char *d = getenv("LR_CKPT"); return d ? d : ""; }
// A checkpoint is the list of waiting cases with their context sets.  The table of known cases is not saved: forgetting a case that has been
// followed can only make the search do it again, never miss one.
static void save(const Pool &pool, const Totals &t, const char *note) {
  string d = ckdir(); if (d.empty()) return;
  FILE *f = popen(("gzip -1 > " + d + "/state.gz.tmp").c_str(), "w");
  map<int, int> id; vector<int> order;
  for (int l = 0; l < 128; l++) { auto &v = pool.d[l]; for (size_t i = v.size(); i;) { u64 m = v[i - 1]; int c = m >> 16, n = m & 0xffff; if (id.emplace(c, order.size()).second) order.push_back(c); i -= 1 + (n + 63) / 64; } }
  vector<array<u64, 2>> keep; // cases that have covered others: hash, then context set and copies lost
  auto note_case = [&](u64 h, u64 d) { int c = (int)(d >> 6 & 0xfffff) - 1; if (id.emplace(c, order.size()).second) order.push_back(c); keep.push_back({h, (u64)id[c] << 6 | (d & 63)}); };
  for (u64 w = 0; w < 1ULL << (BB - 2); w++) for (u64 x = used_main[w]; x; x &= x - 1) { u64 i = w * 64 + __builtin_ctzll(x), e = bucket[i]; note_case(unspread((i >> 4) << (64 - BB) | e >> 26), e & 0x3ffffff); }
  for (u64 w = 0; w < SPILL / 64; w++) for (u64 x = used_spill[w]; x; x &= x - 1) { u64 i = w * 64 + __builtin_ctzll(x); note_case(spill_key[i], spill_val[i]); }
  long head[8] = {20261227, (long)order.size(), t.done, t.skipped, t.seconds, t.before + (long)cases, t.deepest, NC};
  fwrite(head, 8, 8, f);
  for (int c : order) { vector<int> e; int last = 0; each(*sets[c], [&](int i) { e.push_back(i - last); last = i; }); int n = e.size(); fwrite(&n, 4, 1, f); fwrite(e.data(), 4, n, f); }
  for (int l = 0; l < 128; l++) { auto &v = pool.d[l]; size_t n = v.size(); fwrite(&n, 8, 1, f); vector<u64> w = v; for (size_t i = n; i;) { u64 m = w[i - 1]; int k = m & 0xffff; w[i - 1] = (u64)id[m >> 16] << 16 | k; i -= 1 + (k + 63) / 64; } fwrite(w.data(), 8, n, f); }
  size_t kn = keep.size(); fwrite(&kn, 8, 1, f); fwrite(keep.data(), 16, kn, f);
  if (pclose(f)) { puts("checkpoint failed"); return; }
  FILE *p = fopen((d + "/PROGRESS.tmp").c_str(), "w"); fprintf(p, "%s\n", note); fclose(p); rename((d + "/PROGRESS.tmp").c_str(), (d + "/PROGRESS").c_str());
  rename((d + "/state.gz.tmp").c_str(), (d + "/state.gz").c_str());
}
static bool load(Pool &pool, Totals &t) {
  string d = ckdir(); if (d.empty() || access((d + "/state.gz").c_str(), R_OK)) return false;
  FILE *f = popen(("gzip -dc " + d + "/state.gz").c_str(), "r");
  auto get = [&](void *p, size_t n) { if (n && fread(p, 1, n, f) != n) { puts("bad checkpoint"); fflush(stdout); _Exit(5); } };
  long head[8]; get(head, 64); if (head[0] != 20261227 || head[7] != NC) { puts("bad checkpoint"); _Exit(5); }
  t.done = head[2]; t.skipped = head[3]; t.seconds = head[4]; t.before = head[5]; t.deepest = head[6];
  vector<int> id(head[1]);
  for (auto &x : id) { int n; get(&n, 4); vector<int> e(n); get(e.data(), 4 * (size_t)n); Bits b((NC + 63) / 64, 0); int last = 0; for (int y : e) put(b, last += y); x = number(b); }
  for (int l = 0; l < 128; l++) { size_t n; get(&n, 8); vector<u64> w(n); get(w.data(), 8 * n); vector<Case> cs; for (size_t i = n; i;) { u64 m = w[i - 1]; Case c; memset(&c, 0, sizeof c); c.n = m & 0xffff; c.ctx = id[m >> 16]; c.v = -l; int k = (c.n + 63) / 64; for (int j = 0; j < k; j++) c.bits[j] = w[i - 1 - k + j]; i -= 1 + k; cs.push_back(c); }
    for (size_t i = cs.size(); i--;) { Case &c = cs[i]; u64 h = EMPTY; for (int k = 0; k < c.n; k++) h = mix(h, c.at(k)); remember(h, c.ctx, c.v); pool.add(c); } }
  size_t kn; get(&kn, 8); vector<array<u64, 2>> kept(kn); get(kept.data(), 16 * kn);
  for (auto &x : kept) { int c = id[x[1] >> 6], v = -(int)(x[1] & 63); if (x[0] != EMPTY || v) remember(x[0], c, v, true); }
  pclose(f); return true;
}
static void close_set(double seconds, int log2, int threads, double keep, double per_copy, size_t beam) {
  if (beam) BATCH = beam;
  bucket = (atomic<u64> *)big(8ULL << (BB + 4));
  SPILL = 1ULL << log2;
  used_main = (atomic<u64> *)big(1ULL << (BB + 1)); used_spill = (atomic<u64> *)big(SPILL / 8);
  spill_key = (atomic<u64> *)big(8 * SPILL); spill_val = (atomic<unsigned> *)big(4 * SPILL);
  signal(SIGTERM, on_term);
  Pool pool; Totals t;
  int everything = all_contexts();
  remember(EMPTY, everything, 0);
  if (!load(pool, t)) { Case root; memset(&root, 0, sizeof root); root.ctx = everything; pool.add(root); }
  else { printf("resumed: %zu waiting, %ld done before\n", pool.total, t.done); fflush(stdout); }
  vector<Worker> ws(threads);
  for (auto &w : ws) { w.keep = keep; w.per_copy = per_copy; }
  auto t0 = chrono::steady_clock::now(); long old = t.seconds;
  auto time = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  double next = 5, ck = 240; long stuck = 0;
  while (pool.total) {
    if (time() > seconds || asked_to_stop) { puts("STOPPED: not closed"); t.seconds = old + time(); save(pool, t, ("stopped after " + to_string(t.done) + " cases followed").c_str()); fflush(stdout); _Exit(10); }
    vector<Case> cur; Case c;
    for (int l = 127; l >= 0 && cur.size() < BATCH; l--) while (cur.size() < BATCH && pool.take(l, c)) cur.push_back(c);
    atomic<size_t> at{0}; atomic<long> skipped{0}; vector<thread> th;
    for (auto &w : ws) th.emplace_back([&] { long sk = 0; for (size_t i; (i = at.fetch_add(64)) < cur.size();) for (size_t j = i; j < min(cur.size(), i + 64); j++) if (obsolete(w, cur[j])) sk++; else w.step(cur[j]); skipped += sk; });
    for (auto &x : th) x.join();
    t.skipped += skipped; t.done += cur.size() - skipped;
    for (auto &w : ws) { for (auto &f : w.found) pool.add(f); w.found.clear(); t.deepest = min(t.deepest, w.deepest); stuck += w.stuck; w.stuck = 0; }
    if (stuck) { puts("STUCK CASE: the result would not be a proof"); fflush(stdout); _Exit(3); }
    if (time() > next || !pool.total) {
      next = time() + min(60.0, 5 + time() * 0.25); int top = 0; for (int l = 127; l >= 0 && !top; l--) if (pool.n[l]) top = l;
      char b[900]; int k = snprintf(b, 400, "%lds: %ld cases, waiting %zu, stepped %ld, skipped %ld, ever %d, sets %d, spilled %llu | waiting by copies lost:", old + (long)time(), t.before + (long)cases, pool.total, t.done, t.skipped, -t.deepest, (int)set_count, (u64)spilled);
      for (int l = 1; l <= top; l += 1 + l / 12) k += snprintf(b + k, 900 - k, " %d:%zu", l, pool.n[l]);
      puts(b); fflush(stdout);
      if (time() > ck) { ck = time() + 480; t.seconds = old + time(); save(pool, t, b); }
    }
  }
  t.seconds = old + time(); char b[300];
  snprintf(b, 300, "CLOSED: %ld cases, %ld stepped, no allowed tape loses more than %d copies, %ld s", t.before + (long)cases, t.done, -t.deepest, t.seconds); puts(b);
  save(pool, t, b); fflush(stdout);
}

// ---------- test against the machine ----------
static mt19937 rng(1);
static string random_store(int end, int len, int *first) { // an allowed word that ends in the context `end`
  string s;
  int c = end;
  while ((int)s.size() < len) {
    vector<pair<int, int>> o;
    for (int b = 0; b < 2; b++) for (int i : before[b][c]) o.push_back({b, i});
    if (o.empty()) return "";
    auto x = o[rng() % o.size()];
    for (auto &z : o) if (z.first == 0 && (name[z.second] & 63) == 1 && rng() % 2) x = z; // more empty runs than by chance
    s += '0' + x.first; c = x.second;
  }
  reverse(s.begin(), s.end());
  *first = c;
  return s;
}
static void test(double seconds) {
  auto t0 = chrono::steady_clock::now();
  auto time = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  long seen = 0, listed = 0, missing = 0, keys = 0;
  while (time() < seconds / 2) { // the table
    int key = rng() % (2 * NC);
    if (go[key / 2][key & 1] < 0) continue;
    keys++;
    set<int> got;
    for (int rep = 0; rep < 5000; rep++) {
      int c = -1;
      string u = random_store(key / 2, 150, &c);
      if (u.empty()) break;
      int h = u.size() - 1, q = C, L = u.size();
      for (long n = 0; n < 100000 && h >= 0; n++) {
        if (h == L) {
          if (!(key & 1) && q == B) { h--; q = C; continue; }
          if ((key & 1) && q == A) { h--; q = D; continue; }
          if ((key & 1) && q == D) { u.back() = '1'; q = REFILL; }
          for (char x : u) if (c >= 0) c = go[c][x - '0'];
          got.insert(c < 0 ? -1 : q * ST + c);
          break;
        }
        int k = 2 * q + (u[h] - '0');
        if (to[k] < 0) { got.insert(-2); break; }
        u[h] = '0' + wr[k]; h += mv[k]; q = to[k];
      }
    }
    seen += got.size(); listed += back[key].size();
    for (int x : got) missing += !back[key].count(x);
  }
  printf("table: %ld entries tried, %ld returns seen, %ld listed there, %ld seen but not listed\n", keys, seen, listed, missing);
  Worker w; // whole steps
  vector<Worker::Result> rs;
  w.record = &rs;
  int everything = all_contexts();
  long steps = 0, absent = 0, halts = 0;
  map<int, long> change;
  const int COPIES = 60, LEN = 400;
  while (time() < seconds) {
    int end = rng() % NC, j = end, c = -1;
    for (int k = 0; k < 4 && j >= 0; k++) { j = go[j][1]; if (j >= 0) j = go[j][0]; }
    if (j < 0) continue;
    string t = random_store(end, LEN, &c);
    if (t.empty()) continue;
    Case y;
    memset(&y, 0, sizeof y);
    y.n = rng() % 90; y.v = -20; y.ctx = everything;
    for (int k = 0; k < y.n; k++) if (t[LEN - 1 - k] == '1') y.bits[k >> 6] |= 1ULL << (k & 63);
    for (int k = 0; k < COPIES; k++) t += "10";
    int h = LEN - 1, q = C;
    bool turned = false;
    for (long n = 0; n < 200000 && h >= 0; n++) {
      if (h == (int)t.size()) { t += '0'; if (q == B) { turned = true; break; } }
      int k = 2 * q + (t[h] - '0');
      if (to[k] < 0) { halts++; break; }
      t[h] = '0' + wr[k]; h += mv[k]; q = to[k];
    }
    if (!turned) continue;
    rs.clear();
    w.step(y);
    vector<int> at(t.size() + 1, -1);
    at[0] = c;
    for (size_t k = 0; k < t.size(); k++) if (at[k] >= 0) at[k + 1] = go[at[k]][t[k] - '0'];
    bool ok = false;
    for (auto &r : rs) {
      long e = (long)t.size() - 2L * (COPIES + r.v - y.v), b = e - (long)r.w.size();
      if (b < 0 || e > (long)t.size() || at[b] < 0 || !((*sets[r.ctx])[at[b] >> 6] >> (at[b] & 63) & 1)) continue;
      bool same = true;
      for (long k = 0; k < (long)r.w.size() && same; k++) same = t[b + k] - '0' == r.w[k];
      if (same) { ok = true; change[r.v - y.v]++; break; }
    }
    steps++; absent += !ok;
  }
  printf("steps: %ld tried, %ld with a result that is not listed, %ld halts, %ld stuck; change of the tail:", steps, absent, halts, w.stuck);
  for (auto &x : change) printf(" %+d: %ld", x.first, x.second);
  puts("");
}

int main(int argc, char **argv) {
  if (argc < 4) { puts("usage: tail_fall close LIMIT SECONDS LOG2SLOTS THREADS [KEEP PER_COPY [BEAM]] | tail_fall test LIMIT SECONDS"); return 1; }
  string mode = argv[1];
  int limit = atoi(argv[2]);
  read_table();
  auto all = pieces(machine_runs(1000000));
  int longest = 0;
  set<pair<u64, int>> ps;
  for (auto &p : all) {
    int m = p.second;
    for (int i = 0; i < RUNS - 1; i++) m = max(m, (int)(p.first >> (6 * i) & 63) - 1);
    longest = max(longest, m);
    if (m < limit) ps.insert(p);
  }
  if (const char *files = getenv("PIECES")) {
    stringstream names(files);
    for (string name; getline(names, name, ':');) {
      ifstream f(name);
      set<pair<u64, int>> listed;
      for (int a, b, c, d; f >> a >> b >> c >> d;) listed.insert({shift(shift(shift(0, a), b), c), d});
      for (auto it = ps.begin(); it != ps.end();) it = listed.count(*it) ? next(it) : ps.erase(it);
    }
  }
  printf("%zu pieces of %d runs, longest run %d; %zu with runs shorter than %d\n", all.size(), RUNS, longest, ps.size(), limit);
  contexts(ps);
  build_table();
  fflush(stdout);
  if (mode == "test") test(atof(argv[3]));
  else if (argc < 6) puts("close needs LOG2SLOTS and THREADS");
  else close_set(atof(argv[3]), atoi(argv[4]), atoi(argv[5]), argc > 7 ? atof(argv[6]) : 60, argc > 7 ? atof(argv[7]) : 4, argc > 8 ? atol(argv[8]) : 0);
  fflush(stdout);
  _Exit(0);
}
