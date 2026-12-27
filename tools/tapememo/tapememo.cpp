// tapememo: exact accelerated run of a 2-symbol, 6-state (or smaller) Turing machine from blank tape. See README.md.
//
// The tape is a binary tree over blocks of CELLS cells; equal pieces are one node. run(node, side, state) follows the head
// from the edge of a node until it leaves the node again, and is remembered: new node, exit, exact number of steps.
// Nothing about time is part of the key, so a stretch of tape that is met again in the same state is never run again.
// Every round ends after a budget of work with the head anywhere in the tape. Then the tape is written out as words with
// repeat counts, and a new tree is built in which borders that the head crosses rarely are near the root. A run of n
// equal words is a tree with about 2 log n different nodes.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <gmp.h>
#include <string>
#include <sys/mman.h>
#include <sys/resource.h>
#include <unistd.h>
#include <unordered_map>
#include <vector>
#ifndef CELLS
#define CELLS 8                                            // cells in a block, up to 8
#endif
typedef uint8_t u8; typedef uint32_t u32; typedef uint64_t u64; typedef int64_t i64;
using std::vector; using std::string;

static double now() { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
template <class T> static T* reserve(u64 n) {
  void* p = mmap(nullptr, n * sizeof(T), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) { perror("mmap"); exit(3); }
  return (T*)p;
}
static u64 mix(u64 x) { x ^= x >> 31; x *= 0x7fb5d329728ea185ull; x ^= x >> 27; x *= 0x81dadef4bc2dd44dull; return x ^ x >> 33; }

// ---------------------------------------------------------------- exact step counts
static const int LIMBS = 256;                              // up to 2^16384 steps
struct TooMany {};
static u64* limbs; static u64 nlimbs, limbcap;             // counts of the remembered runs: length, then the limbs
struct Count {
  int n = 1; u64 v[LIMBS]; Count() { v[0] = 0; }
  void add(const u64* p, int k) {
    if (k > n) { memset(v + n, 0, 8 * (k - n)); n = k; }
    u64 c = mpn_add(v, v, n, p, k); if (c) { if (n == LIMBS) throw TooMany(); v[n++] = c; }
  }
  void add(u64 x) { add(&x, 1); }
  u32 store() const { u64 at = nlimbs; limbs[at] = n; memcpy(limbs + at + 1, v, 8 * n); nlimbs += n + 1; return at; }
  double log10() const { mpz_t z; mpz_roinit_n(z, (mp_srcptr)v, n); if (!mpz_sgn(z)) return 0; long e; double f = mpz_get_d_2exp(&e, z); return ::log10(f) + e * 0.30102999566398120; }
  string str() const { mpz_t z; mpz_roinit_n(z, (mp_srcptr)v, n); char* s = mpz_get_str(nullptr, 10, z); string r = s; free(s); return r; }
};

// ---------------------------------------------------------------- the machine and single blocks
struct Tr { int w, d, s; }; static Tr tr[8][2];            // s = -1: undefined transition
enum { LEFT, RIGHT, PAUSED, HALTED, LOOPS, REACHED };               // how a run ends: out on a side, or inside at a position
struct Leaf { u8 out, exit, state, pos; u32 steps; };
static const u32 BLOCKS = 1 << CELLS;
static Leaf leaves[BLOCKS][12];
static Leaf inblock(int c, int p, int s, u64 most = ~0ull) {
  for (u32 t = 0;; t++) {
    if (p < 0 || p >= CELLS) return {u8(c), u8(p < 0 ? LEFT : RIGHT), u8(s), 0, t};
    if (t > 8 * CELLS * BLOCKS) return {u8(c), LOOPS, u8(s), u8(p), t};
    if (t == most) return {u8(c), REACHED, u8(s), u8(p), t};
    const Tr& a = tr[s][c >> p & 1]; if (a.s < 0) return {u8(c), HALTED, u8(s), u8(p), t};
    c = (c & ~(1 << p)) | a.w << p; p += a.d; s = a.s;
  }
}

// ---------------------------------------------------------------- nodes; the first BLOCKS nodes are the single blocks
struct Node { u32 l, r, next, unit; u64 len, count; };     // the node is count times the node unit
static Node* nodes; static u32 *nodetab, nnodes, nodecap, nodemask;
static u32 pair(u32 l, u32 r) {
  u32& slot = nodetab[mix(u64(l) << 32 | r) & nodemask];
  for (u32 i = slot; i; i = nodes[i].next) if (nodes[i].l == l && nodes[i].r == r) return i;
  u32 i = nnodes++; const Node &a = nodes[l], &b = nodes[r]; bool same = a.unit == b.unit;
  nodes[i] = {l, r, slot, same ? a.unit : i, a.len + b.len, same ? a.count + b.count : 1};
  slot = i; return i;
}
static u32 power(u32 u, u64 n) {                           // n times u
  if (n == 1) return u;
  u32 a = power(u, n / 2); return pair(n & 1 ? pair(a, u) : a, a);
}

// ---------------------------------------------------------------- remembered runs
struct Rec { u32 node, out, next, steps, first; u32 kids, crossings; u8 key, exit, state, start; };
static Rec* recs; static u32 *rectab, nrecs = 1, reccap, recmask;
static u32* log_; static u64 nlog, logcap;                 // the inner runs of each record, in order
struct Res { u32 node; u8 exit, state; u64 pos; u32 rec; };  // pos: cell of the node, for ends inside it
static u64 work, budget; static double deadline;
static vector<u32> kidstack;

// with --stop: the steps left until the wanted step; a run may be used only if it ends before that
static bool stopping = false; static mpz_t left_;
static bool fits(const u64* p, int k) {
  if (!stopping) return true;
  mpz_t z; mpz_roinit_n(z, (mp_srcptr)p, k); if (mpz_cmp(z, left_) >= 0) return false;
  mpz_sub(left_, left_, z); return true;
}
static Res block(u32 n, int pos, int s, Count& t) {        // a single block, the head inside
  Leaf f = inblock(n, pos, s, stopping && mpz_fits_ulong_p(left_) ? mpz_get_ui(left_) : ~0ull);
  if (stopping) mpz_sub_ui(left_, left_, f.steps);
  t.add(f.steps); return {f.out, f.exit, f.state, f.pos, 0};
}
static Res run(u32 n, int side, int s, Count& t);
// the head enters child `at` of the pair (l, r) on its side `side`; t0 steps were already made in this node
static Res follow(u32 l, u32 r, int at, int side, int s, Count& t, u32 key, u32 node, u32 crossings) {
  size_t base = kidstack.size(); int start = at; Res q; u8 exit; u64 pos = 0; Count sum;
  for (;;) {
    if (++work > budget || ((work & 0xfff) == 0 && now() > deadline)) {
      budget = 0; exit = PAUSED; q.state = s; u32 c = at ? r : l; pos = (at ? nodes[l].len * CELLS : 0) + (side ? nodes[c].len * CELLS - 1 : 0); break;
    }
    q = run(at ? r : l, side, s, sum); (at ? r : l) = q.node; s = q.state; kidstack.push_back(q.rec);
    if (q.exit > RIGHT) { exit = q.exit; pos = q.pos + (at ? nodes[l].len * CELLS : 0); break; }
    if (q.exit == at) { exit = at; break; }
    crossings++; side = at; at = 1 - at;                   // out of the right child to the left: into the left child on its right side
  }
  Res R{pair(l, r), exit, u8(s), pos, nrecs++};
  Rec& e = recs[R.rec]; e = {node, R.node, 0, sum.store(), u32(nlog), u32(kidstack.size() - base), crossings, u8(key), exit, u8(s), u8(start)};
  memcpy(log_ + nlog, kidstack.data() + base, 4 * e.kids); nlog += e.kids; kidstack.resize(base);
  if (exit <= RIGHT && node) { u32& slot = rectab[mix(u64(node) << 4 | key) & recmask]; e.next = slot; slot = R.rec; }
  t.add(sum.v, sum.n); return R;
}
static Res run(u32 n, int side, int s, Count& t) {
  if (n < BLOCKS && stopping) return block(n, side ? CELLS - 1 : 0, s, t);
  if (n < BLOCKS) { const Leaf& f = leaves[n][s * 2 + side]; t.add(f.steps); return {f.out, f.exit, f.state, f.pos, 0}; }
  u32 key = s * 2 + side;
  for (u32 i = rectab[mix(u64(n) << 4 | key) & recmask]; i; i = recs[i].next)
    if (recs[i].node == n && recs[i].key == key) {
      const Rec& e = recs[i]; if (!fits(limbs + e.steps + 1, limbs[e.steps])) break;
      t.add(limbs + e.steps + 1, limbs[e.steps]); return {e.out, e.exit, e.state, 0, i}; }
  return follow(nodes[n].l, nodes[n].r, side, side, s, t, key, n, 0);
}
static Res inside(u32 n, u64 pos, int s, Count& t) {       // the head starts on cell pos of node n
  if (n < BLOCKS) return block(n, pos, s, t);
  u32 l = nodes[n].l, r = nodes[n].r; u64 ll = nodes[l].len * CELLS; int at = pos >= ll;
  Count sum; Res q = inside(at ? r : l, at ? pos - ll : pos, s, sum); (at ? r : l) = q.node;
  t.add(sum.v, sum.n);
  if (q.exit > RIGHT || q.exit == at) {                    // no crossing of this border, but the runs inside count
    if (q.exit > RIGHT && at) q.pos += ll;
    u32 k = nrecs++; recs[k] = {0, 0, 0, 0, u32(nlog), 1, 0, 0, q.exit, q.state, u8(at)}; log_[nlog++] = q.rec;
    return {pair(l, r), q.exit, q.state, q.pos, k};
  }
  // go on in the other child; the first run becomes the first kid of a record that starts there
  Res R = follow(l, r, 1 - at, at ? RIGHT : LEFT, q.state, t, 0, 0, 1);
  u32 k = nrecs++; recs[k] = recs[R.rec]; recs[k].first = nlog; recs[k].start = at; recs[k].kids++;
  log_[nlog++] = q.rec; memcpy(log_ + nlog, log_ + recs[R.rec].first, 4 * u64(recs[R.rec].kids)); nlog += recs[R.rec].kids;
  R.rec = k; return R;
}

// ---------------------------------------------------------------- the tape between rounds: words with repeat counts
struct Token { string w; u64 n; };                         // w: blocks
static const size_t WORD = 7;
static const u64 OPEN = 64;                               // this many blocks at each end of a run are single items of the tree
static void push(vector<Token>& T, const string& w, u64 n) {
  T.push_back({w, n});
  for (bool again = true; again;) {
    again = false; size_t k = T.size();
    if (k >= 2 && T[k - 1].w == T[k - 2].w) { T[k - 2].n += T[k - 1].n; T.pop_back(); again = true; continue; }
    // the last p single blocks repeat the word before them
    for (size_t p = 2; p <= WORD && p < k && !again; p++) {
      if (T[k - p].w.size() != 1 || T[k - p].n != 1) break;
      if (T[k - 1].w.size() != 1 || T[k - 1].n != 1) break;
      string x; for (size_t i = k - p; i < k; i++) x += T[i].w;
      if (T[k - p - 1].w == x) { T.resize(k - p); T.back().n++; again = true; }
      else if (k >= 2 * p) {
        bool eq = true; for (size_t i = 0; i < p && eq; i++) { const Token& a = T[k - 2 * p + i]; eq = a.n == 1 && a.w.size() == 1 && a.w[0] == x[i]; }
        if (eq) { T.resize(k - 2 * p); T.push_back({x, 2}); again = true; }
      }
    }
  }
}
static void word(u32 n, string& s) { if (n < BLOCKS) { s += char(n); return; } word(nodes[n].l, s); word(nodes[n].r, s); }
static void flatten(u32 n, vector<Token>& T) {
  if (n < BLOCKS) return push(T, string(1, char(n)), 1);
  const Node& a = nodes[n];
  if (a.count > 1 && nodes[a.unit].len <= WORD) { string w; word(a.unit, w); return push(T, w, a.count); }
  flatten(a.l, T); flatten(a.r, T);
}

struct Builder {                                           // the tree with the rarest borders near the root
  const vector<u32>& it; const vector<int>& w; int lg = 0; vector<vector<int>> lo, hi;   // leftmost and rightmost smallest
  Builder(const vector<u32>& i, const vector<int>& ww) : it(i), w(ww) {
    int m = w.size(); if (!m) return;
    vector<int> id(m); for (int k = 0; k < m; k++) id[k] = k;
    lo.push_back(id); hi.push_back(id);
    for (int b = 1; 2 * b <= m; b *= 2) {
      vector<int> x(m - 2 * b + 1), y(m - 2 * b + 1); auto &p = lo.back(), &q = hi.back();
      for (int k = 0; k + 2 * b <= m; k++) { x[k] = w[p[k + b]] < w[p[k]] ? p[k + b] : p[k]; y[k] = w[q[k]] < w[q[k + b]] ? q[k] : q[k + b]; }
      lo.push_back(x); hi.push_back(y);
    }
  }
  int first(int i, int j) { int b = 31 - __builtin_clz(j - i); int x = lo[b][i], y = lo[b][j - (1 << b)]; return w[y] < w[x] ? y : x; }
  int last(int i, int j) { int b = 31 - __builtin_clz(j - i); int x = hi[b][i], y = hi[b][j - (1 << b)]; return w[x] < w[y] ? x : y; }
  u32 tree(int i, int j) {                                 // items i..j-1; border k is between items k and k+1
    if (j - i == 1) return it[i];
    int m = (i + j - 1) / 2, a = last(i, m + 1), k = a;
    if (m + 1 < j - 1) { int b = first(m + 1, j - 1); if (w[b] < w[a] || (w[b] == w[a] && b - m < m - a)) k = b; }
    u32 l = tree(i, k + 1); return pair(l, tree(k + 1, j));
  }
};

// how often each border was crossed in this round: the records at each place of the tree, with how often they were used
typedef long double real;                                  // the rates of two borders may differ by a factor 10^4000
typedef vector<std::pair<u32, real>> Used;
struct Seen { u32 stamp, at; }; static Seen* seen; static u32 stamps = 1;   // place of a record in the list being made
static void crossings(u32 n, u64 at, Used& S, std::unordered_map<u64, real>& G) {
  if (n < BLOCKS || S.empty() || (nodes[n].count > 1 && nodes[n].len > OPEN)) return;
  u32 t = stamps; stamps += 2;
  Used a[2]; real c = 0; u64 mid = at + nodes[nodes[n].l].len; bool deep[2] = {nodes[n].l >= BLOCKS, nodes[n].r >= BLOCKS};
  for (auto& x : S) {
    const Rec& e = recs[x.first]; c += x.second * e.crossings;
    for (u32 i = 0; i < e.kids; i++) {
      int s = (e.start + i) & 1; u32 k = log_[u64(e.first) + i]; if (!deep[s] || !k) continue;
      Seen& q = seen[k]; if (q.stamp == t + s) a[s][q.at].second += x.second; else { q = {t + s, u32(a[s].size())}; a[s].push_back({k, x.second}); }
    }
  }
  G[mid] += c; Used().swap(S);
  crossings(nodes[n].l, at, a[0], G); crossings(nodes[n].r, mid, a[1], G);
}

static void clear() {
  memset(nodetab, 0, (u64(nodemask) + 1) * 4); memset(rectab, 0, (u64(recmask) + 1) * 4);
  nnodes = BLOCKS; nrecs = 1; nlog = 0; nlimbs = 0;
}
int main(int argc, char** argv) {
  rlimit rl; getrlimit(RLIMIT_STACK, &rl);
  if (rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur < (rlim_t(1) << 32) && !getenv("TM_STACK")) {
    rl.rlim_cur = rl.rlim_max == RLIM_INFINITY ? (rlim_t(1) << 32) : rl.rlim_max; setrlimit(RLIMIT_STACK, &rl); setenv("TM_STACK", "1", 1); execv("/proc/self/exe", argv);
  }
  double secs = 10, gb = 2, maxlog = 1e9; string m, stop; bool verbose = false, tape = false; u64 bud = 100000; int points = 0;
  for (int i = 1; i < argc; i++) {
    string a = argv[i]; auto next = [&] { return i + 1 < argc ? argv[++i] : (char*)"0"; };
    if (a == "--seconds") secs = atof(next()); else if (a == "--gb") gb = atof(next()); else if (a == "--budget") bud = atof(next());
    else if (a == "--stop") stop = next(); else if (a == "--points") points = atoi(next()); else if (a == "--max-log") maxlog = atof(next());
    else if (a == "--verbose") verbose = true; else if (a == "--tape") tape = true; else m = a;
  }
  if (m.size() < 6 || m.size() > 41) { fprintf(stderr, "usage: tapememo MACHINE [--seconds S] [--gb G] [--budget WORK] [--points N] [--stop STEPS] [--max-log X] [--tape] [--verbose]\n"); return 2; }
  int states = (m.size() + 1) / 7;
  for (int s = 0; s < states; s++) for (int c = 0; c < 2; c++) {
    const char* q = m.c_str() + 7 * s + 3 * c; int to = q[2] - 'A';
    tr[s][c] = q[0] == '-' || to < 0 || to >= states ? Tr{0, 0, -1} : Tr{q[0] - '0', q[1] == 'R' ? 1 : -1, to};
  }
  for (u32 c = 0; c < BLOCKS; c++) for (int s = 0; s < states; s++) for (int d = 0; d < 2; d++) leaves[c][s * 2 + d] = inblock(c, d ? CELLS - 1 : 0, s);
  // memory: per unit of work at most one record and one log entry, a few nodes, and the step counts
  double unit = gb * 1e9 / 230; nodecap = 1.6 * unit; reccap = unit; logcap = 4 * unit; limbcap = 8 * unit;
  nodemask = recmask = 1; while (nodemask < nodecap) nodemask = nodemask * 2 + 1; while (recmask < reccap) recmask = recmask * 2 + 1;
  nodemask >>= 1; recmask >>= 1;
  nodes = reserve<Node>(u64(nodecap) + (1 << 24)); recs = reserve<Rec>(u64(reccap) + (1 << 24)); log_ = reserve<u32>(logcap + (1 << 26)); limbs = reserve<u64>(limbcap + (u64(1) << 30));
  seen = reserve<Seen>(u64(reccap) + (1 << 24));
  nodetab = reserve<u32>(u64(nodemask) + 1); rectab = reserve<u32>(u64(recmask) + 1);
  for (u32 i = 0; i < BLOCKS; i++) nodes[i] = {0, 0, 0, i, 1, 1};
  clear();
  mpz_init(left_); if (!stop.empty()) { stopping = true; mpz_set_str(left_, stop.c_str(), 10); }
  double t0 = now(); deadline = t0 + secs;
  vector<Token> T; T.push_back({string(1, 0), 16}); u64 pos = 8 * CELLS; int s = 0; i64 origin = -8; Count steps; u64 total = 0, rounds = 0, clears = 0; string end = "ran";
  std::unordered_map<u64, real> G;   // borders by block number, counted from `origin`
  auto digest = [&] {                                      // state, head, extent and a hash of the cells, for check.py
    u64 len = 0; for (auto& x : T) len += x.n * x.w.size();
    printf("AT %s ", steps.str().c_str()); if (len > (1 << 27)) { printf("long\n"); return; }
    string c; for (auto& x : T) for (u64 i = 0; i < x.n; i++) c += x.w;
    u64 a = 0, b = c.size() * CELLS - 1; auto bit = [&](u64 i) { return u8(c[i / CELLS]) >> (i % CELLS) & 1; };
    while (a < pos && !bit(a)) a++;
    while (b > pos && !bit(b)) b--;
    u64 h = 1469598103934665603ull; for (u64 i = a; i <= b; i++) h = (h ^ bit(i)) * 1099511628211ull;
    printf("%c %lu %lu %016lx\n", 'A' + s, (unsigned long)(pos - a), (unsigned long)(b - a + 1), (unsigned long)h);
  };
  try {
    while (now() < deadline && steps.log10() < maxlog) {
      // blank room on the sides, a part of the tape so that it is needed rarely
      u64 len = 0; for (auto& x : T) len += x.n * x.w.size();
      string z(1, 0); u64 room = std::max<u64>(16, len / 8);
      if (T.back().w != z || T.back().n < room / 2) push(T, z, room);
      if (T[0].w != z || T[0].n < room / 2) { if (T[0].w == z) T[0].n += room; else T.insert(T.begin(), {z, room}); pos += room * CELLS; origin -= room; }
      if (nnodes > nodecap / 2 || nrecs > reccap / 2 || nlog > logcap / 2 || nlimbs > limbcap / 2) { clear(); clears++; }
      vector<u32> items; vector<int> w; u64 at = 0;
      auto item = [&](u32 node) {                          // the next item, and the border before it
        if (at) { auto g = G.find(origin + at); real v = g != G.end() ? g->second : 0; w.push_back(int(floorl(2 * log2l(v + 1e-4900L)))); }
        items.push_back(node); at += nodes[node].len;
      };
      for (auto& x : T) {
        u64 k = x.w.size(), out = std::min(x.n, OPEN / k), rest = x.n - out, end = std::min(rest, OPEN / k); rest -= end;
        for (u64 i = 0; i < out; i++) for (char c : x.w) item(u8(c));
        if (rest) { u32 u = u8(x.w[0]); for (size_t i = 1; i < k; i++) u = pair(u, u8(x.w[i])); item(power(u, rest)); }
        for (u64 i = 0; i < end; i++) for (char c : x.w) item(u8(c));
      }
      Builder B(items, w); u32 root = B.tree(0, items.size());
      if (root < BLOCKS) root = pair(root, 0);
      budget = std::min<u64>(bud, std::min<u64>(reccap - nrecs, std::min<u64>((nodecap - nnodes) / 2, (logcap - nlog) / 2))); work = 0;
      Res q = inside(root, pos, s, steps); total += work; rounds++;
      s = q.state; bool outside = q.exit <= RIGHT; u64 full = nodes[root].len * CELLS;
      if (stamps > 4000000000u) { memset(seen, 0, sizeof(Seen) * u64(reccap)); stamps = 1; }
      std::unordered_map<u64, real> g; Used S{{q.rec, 1.0L}}; if (q.rec) crossings(root, origin, S, g);
      real mx = 0, mG = 0; for (auto& x : g) mx = std::max(mx, x.second); for (auto& x : G) mG = std::max(mG, x.second);
      if (mx > 0) { for (auto& x : g) x.second /= mx; for (auto& x : G) { real v = 0.2L * x.second / mG; if (v > 1e-4890L) g[x.first] += v; } G.swap(g); }
      T.clear(); flatten(q.node, T);
      if (outside) {                                       // one block of blank tape under the head
        if (q.exit == LEFT) { if (T[0].w == z) T[0].n++; else T.insert(T.begin(), {z, 1}); origin--; pos = CELLS - 1; } else { push(T, string(1, 0), 1); pos = full; }
      } else pos = q.pos;
      if (verbose) printf("round %lu  10^%.3f steps  %.1f s  work %lu  tokens %zu  blocks %lu  nodes %u  records %u  exit %d\n", (unsigned long)rounds, steps.log10(), now() - t0, (unsigned long)work, T.size(), (unsigned long)len, nnodes, nrecs, q.exit);
      if (points > 0) { digest(); points--; }
      if (q.exit == HALTED) { end = "halts"; break; }
      if (q.exit == REACHED) { end = "reached"; break; }
      if (q.exit == LOOPS) { end = "never halts"; break; }
    }
  } catch (TooMany&) { end = "count too long"; }
  u64 len = 0; for (auto& x : T) len += x.n * x.w.size();
  if (tape || end != "ran") { digest(); for (auto& x : T) { for (char c : x.w) for (int i = 0; i < CELLS; i++) putchar('0' + (u8(c) >> i & 1)); if (x.n > 1) printf("^%lu", (unsigned long)x.n); putchar(' '); } puts(""); }
  printf("RESULT {\"end\": \"%s\", \"seconds\": %.1f, \"log10_steps\": %.3f, \"rounds\": %lu, \"work\": %lu, \"clears\": %lu, \"cells\": %lu, \"tokens\": %zu}\n",
         end.c_str(), now() - t0, steps.log10(), (unsigned long)rounds, (unsigned long)total, (unsigned long)clears, (unsigned long)(len * CELLS), T.size());
}
