/* A guided search for a halting tape, for sides on which oneside.cpp finds none.  (tools/oneside/README.md)
 *   g++ -O3 -std=c++17 -pthread -o guided guided.cpp
 *   guided MACHINE SIDE WIDTH LEVELS SEED NOISE SECONDS DEPTH      e.g. ... L 40000 100 21 0.3 8 12
 * Beam search on the pairs (state, word on the known side) at new free cells: at each level both values of the free cell are tried and the WIDTH best pairs are kept.
 * The score is learned.  Flip 1 to 3 cells of a word the search has reached: if some free tape of up to DEPTH cells then leads to a halt, the word is an example of a
 * dangerous one, and the words the search has reached are examples of harmless ones.  A linear classifier on short pieces of the word (4, 6, 8 and 11 cells, with and
 * without their position) tells them apart; it learns for SECONDS before the search and for half a second every 4 levels.  NOISE times Gumbel noise is added.
 * Beginnings known to halt are stored in a tree, and a word that has one ends the search.
 * Prints the free tape, outward from the head.  Check it with check.py.  "none" proves nothing.  Stretches of more than 20,000 steps are dropped. */
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint64_t u;
typedef string S;
enum { THREADS = 4, STEPS = 20000, SIZE = 200000, SLOTS = 1 << 20 };
static int nx[6][2], wr[6][2], mv[6][2];

static void load(const char *m, bool mirror) {
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *a = m + 7 * s + 3 * b;
    nx[s][b] = a[0] == '-' ? -1 : a[2] - 'A';
    wr[s][b] = a[0] == '1';
    mv[s][b] = (a[1] == 'R') != mirror ? 1 : -1;
  }
}
static int bit(const S &w, size_t i) { return i < w.size() ? w[i] - 48 : 0; }

/* from a free cell with value c to the next one: 1 halt, 0 dropped, 2 there (st, out changed).  far: how many cells of w were read */
static int trip(int &st, const S &w, int c, S &out, int &far) {
  static thread_local vector<char> tape(SIZE);
  char *a = &tape[8];
  int n = w.size(), hi = n + 1, p = 0;
  far = 0;
  memset(&tape[0], 0, n + 64);
  a[0] = c;
  for (int i = 0; i < n; i++) a[1 + i] = w[i] - 48;
  for (int k = 0; k < STEPS; k++) {
    if (p >= hi) { memset(a + hi, 0, p + 40 - hi); hi = p + 40; }
    far = max(far, p);
    int b = a[p];
    if (nx[st][b] < 0) return 1;
    a[p] = wr[st][b]; p += mv[st][b]; st = nx[st][b];
    if (p < 0) {
      while (hi > 0 && !a[hi - 1]) hi--;
      out.resize(hi);
      for (int i = 0; i < hi; i++) out[i] = 48 + a[i];
      return 2;
    }
  }
  return 0;
}

/* beginnings from which some free tape leads to a halt; the first six nodes are the states */
static vector<array<int, 2>> child(6, {0, 0});
static vector<char> dead(6, 0);
static int known(int q, const S &w) {
  for (int x = q, i = 0;; i++) {
    if (dead[x]) return i;
    x = child[x][bit(w, i)];
    if (!x || i > (int)w.size() + 60) return -1;
  }
}
static void store(int q, const S &w, int k) {
  int x = q;
  for (int i = 0; i < k && !dead[x]; i++) {
    int b = bit(w, i);
    if (!child[x][b]) { child.push_back({0, 0}); dead.push_back(0); child[x][b] = child.size() - 1; }
    x = child[x][b];
  }
  dead[x] = 1;
}
static int danger(int q, const S &w, int depth, long &budget) { /* length of a halting beginning, or -1 */
  int k = known(q, w);
  if (k >= 0 || depth <= 0 || budget-- <= 0) return k;
  for (int c = 0; c < 2; c++) {
    int st = q, far;
    S o;
    int r = trip(st, w, c, o, far);
    if (r == 0) continue;
    if (r == 2) { int z = danger(st, o, depth - 1, budget); if (z < 0) continue; far = max(far, z - 1); } /* the new word starts one cell further out */
    store(q, w, far);
    return far;
  }
  return -1;
}

static vector<float> weight(SLOTS, 0.f);
static float bias = 0;
static int features(int q, const S &w, int *f) {
  int n = 0, len = min<int>(w.size() + 4, 70);
  unsigned v = 0;
  for (int i = 0; i < len; i++) {
    v = v * 2 + bit(w, i);
    for (int k : {4, 6, 8, 11}) {
      if (i + 1 < k) continue;
      unsigned g = v & ((1u << k) - 1);
      int place = i < 12 ? i : 12 + (i - 12) / 12;
      f[n++] = ((((u)g << 8 | k) * 0x9E3779B97F4A7C15ull) >> 40) % SLOTS;
      f[n++] = (((((u)g << 8 | k) * 977 + place * 31 + q) * 0xD6E8FEB86659FD93ull) >> 40) % SLOTS;
    }
  }
  return n;
}
static float score(int q, const S &w) { int f[700], n = features(q, w, f); float z = bias; for (int i = 0; i < n; i++) z += weight[f[i]]; return z; }
static void learn(int q, const S &w, int dangerous) {
  int f[700], n = features(q, w, f);
  float g = (dangerous - 1 / (1 + exp(-score(q, w)))) * 0.01f;
  for (int i = 0; i < n; i++) weight[f[i]] += g;
  bias += g;
}
struct Node { int q; S w; };
static mt19937_64 R;
static int DEPTH;
static void train(const vector<Node> &from, double seconds) {
  clock_t t0 = clock();
  while (double(clock() - t0) / CLOCKS_PER_SEC < seconds) {
    Node x = from[R() % from.size()];
    int len = min<int>(x.w.size() + 4, 60);
    for (int i = 1 + R() % 3; i; i--) { int p = R() % len; if ((int)x.w.size() <= p) x.w.resize(p + 1, '0'); x.w[p] ^= 1; }
    long budget = 600;
    if (danger(x.q, x.w, DEPTH, budget) >= 0) learn(x.q, x.w, 1);
    else if (R() % 3 == 0) learn(x.q, x.w, 0);
    const Node &y = from[R() % from.size()];
    learn(y.q, y.w, 0);
  }
}
/* the free cells that lead from a known beginning to its halt */
static bool finish(int q, const S &w, int depth, S &bits) {
  if (depth < 0 || known(q, w) < 0) return false;
  for (int c = 0; c < 2; c++) {
    int st = q, far;
    S o;
    int r = trip(st, w, c, o, far);
    if (!r) continue;
    bits += char(48 + c);
    if (r == 1 || finish(st, o, depth - 1, bits)) return true;
    bits.pop_back();
  }
  return false;
}
int main(int c, char **v) {
  if (c < 9) return 2;
  load(v[1], v[2][0] == 'L');
  size_t width = atol(v[3]);
  int levels = atoi(v[4]), seed = atoi(v[5]), far, st = 0;
  double noise = atof(v[6]);
  DEPTH = atoi(v[8]);
  R.seed(seed);
  S o, bits;
  if (trip(st, "", 0, o, far) != 2) return 1;
  vector<Node> beam{{st, o}}, base = beam;
  unordered_set<S> have;
  for (size_t i = 0; i < base.size() && base.size() < 60000; i++) for (int b = 0; b < 2; b++) {
    st = base[i].q;
    int r = trip(st, base[i].w, b, o, far);
    if (r == 1) { puts("halts early: use oneside"); return 0; }
    if (r == 2 && have.insert(char('A' + st) + o).second) base.push_back({st, o});
  }
  train(base, atof(v[7]));
  vector<vector<pair<int, char>>> back;
  unordered_set<size_t> seen;
  hash<S> h;
  for (int d = 0; d < levels; d++) {
    struct Next { double s; int parent; char cell; Node x; };
    vector<vector<Next>> part(THREADS);
    vector<array<int, 3>> hit(THREADS, {-1, 0, 0});
    atomic<bool> stop(false);
    vector<thread> pool;
    for (int k = 0; k < THREADS; k++) pool.emplace_back([&, k] {
      mt19937_64 r2(5489ull + d * 131 + k * 7 + seed * 1000003ull);
      uniform_real_distribution<double> U(1e-9, 1);
      for (size_t i = k; i < beam.size() && !stop; i += THREADS) for (int b = 0; b < 2; b++) {
        int st = beam[i].q, far;
        S o;
        int r = trip(st, beam[i].w, b, o, far);
        if (r == 0 || o.size() > 400) continue;
        if (r == 1 || known(st, o) >= 0) { hit[k] = {(int)i, b, r}; stop = true; return; }
        part[k].push_back({score(st, o) - noise * log(-log(U(r2))), (int)i, (char)b, {st, o}});
      }
    });
    for (auto &t : pool) t.join();
    for (auto &x : hit) if (x[0] >= 0) {
      bits = char(48 + x[1]);
      for (int l = (int)back.size() - 1, i = x[0]; l >= 0; l--) { bits += char(48 + back[l][i].second); i = back[l][i].first; }
      reverse(bits.begin(), bits.end());
      if (x[2] == 2) { st = beam[x[0]].q; trip(st, beam[x[0]].w, x[1], o, far); if (!finish(st, o, 40, bits)) { puts("lost the end of the tape"); return 1; } }
      printf("%s %s %s\n", v[1], v[2], bits.c_str());
      return 0;
    }
    vector<Next> next;
    for (auto &q : part) for (auto &x : q) next.push_back(move(x));
    sort(next.begin(), next.end(), [](const Next &a, const Next &b) { return a.s > b.s; });
    back.emplace_back();
    beam.clear();
    for (auto &x : next) {
      if (beam.size() >= width) break;
      if (seen.insert(h(char('A' + x.x.q) + x.x.w)).second) { back.back().push_back({x.parent, x.cell}); beam.push_back(move(x.x)); }
    }
    if (beam.empty()) break;
    if (d % 4 == 3 && d > 12) train(beam, 0.5);
  }
  puts("none");
}
