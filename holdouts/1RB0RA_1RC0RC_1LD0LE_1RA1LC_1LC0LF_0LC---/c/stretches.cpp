// Can a long stretch of a round word go on losing C-calls although none of its tokens gained in the last rounds?
// Exact for stretches of every length and height: the search is over a finite automaton that allows more than the machine does.
// Rules: formulas() of py/roundmap.py.  A gain is a K or Q whose left neighbour answers B; a loss is a rounding of n.
//
//   stretches run J [BITS HIGH]   automata A_0, A_1, ..., A_J (below); stops when one is empty.  Defaults: BITS = 2, HIGH = 2
//   stretches check WORDS SEED    compares the automaton's step with whole rounds of random words
//
// One round, read from the head to the left, is a transducer.  Its state holds what the token rules need from the right:
// x (D-units) and n (C-calls) modulo a power of 2, at most BITS bits each, the mode that the last token claimed for the next
// one, and the cells that do not make up a token of the new word yet.  Unknown bits are guessed, both ways.
//
// A_0 reads the stretches without a gain, together with the height of the path above its lowest point: 0, ..., HIGH, or "higher".
// A_(j+1) reads the words without a gain whose next word A_j reads.  After each step only the strongly connected parts stay that
// contain a loss (of the last round) and a visit of height 0 (of the last round's path).  If A_J is empty, then a stretch without a gain in J + 1
// rounds in a row, whose last path keeps returning to its lowest height, has only finitely many losses in the last round.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;

enum { V, K, Q };
enum { LOSS = 1, LOW = 2 };
static int BITS = 2, HIGH = 2;

// A number of which only the lowest `known` bits are kept.
struct Low {
  int known = 0, value = 0;
  bool can_be(int bit) const { return !known || (value & 1) == bit; }
  void set(int bits, long v) {
    known = min(bits, BITS);
    value = v & ((1 << known) - 1);
  }
  void twice_plus(int c) { set(known + 1, 2L * value + c); }
  void half_of_sum(int c) { set(max(known - 1, 0), (value + c) >> 1); }     // the caller knows that value + c is even
};

struct State {
  Low x, n;
  int mode = 0;                                              // what the next token answers (1 = B)
  int open = 0;                                              // unread cells: 0, 1, or 2 for 1 1 0
  int code() const { return ((((x.known * 16 + x.value) * 8 + n.known) * 16 + n.value) * 2 + mode) * 3 + open; }
};
struct Step { State to; vector<int> out; bool loss = false, gain = false; };

static bool read_cells(int &open, vector<int> cells, vector<int> &out) {
  vector<int> c = open == 2 ? vector<int>{1, 1, 0} : vector<int>{open};
  c.insert(c.end(), cells.begin(), cells.end());
  size_t i = 0;
  while (c.size() - i > 1) {
    size_t left = c.size() - i;
    if (c[i] && c[i + 1]) {
      if (left > 2 && c[i + 2]) return false;
      if (left < 4) break;
      if (c[i + 3]) return false;
      out.push_back(V);
      i += 4;
    } else if (c[i + 1]) return false;
    else {
      out.push_back(c[i] ? Q : K);
      i += 2;
    }
  }
  open = c.size() - i == 3 ? 2 : c[i];
  return true;
}

static vector<Step> work_out(const State &s, int t) {
  vector<Step> all;
  for (int odd_x = 0; odd_x < (t == V ? 1 : 2); odd_x++) {
    if (t != V && !s.x.can_be(odd_x)) continue;
    Low x = s.x;
    int now = V;
    if (t == V) x.twice_plus(1);
    else {
      x.half_of_sum(!odd_x ? 0 : t == Q ? 1 : -1);
      now = (t == K) == !odd_x ? K : Q;
    }
    for (int left = 0; left < 2; left++) {
      if (s.mode != (now == Q && !left)) continue;
      for (int odd_n = 0; odd_n < 2; odd_n++) {
        if (!s.n.can_be(odd_n)) continue;
        Step r;
        Low n = s.n;
        vector<int> cells;
        if (now == V) {
          if (!left) { cells = {0, 1, 1, 0}; n.twice_plus(0); }
          else {
            cells = {0, !odd_n, 0, 1};
            r.loss = !odd_n;
            n.set(max(n.known, 1), odd_n ? (n.known ? n.value : 1) : n.value - 1);
          }
        } else if (now == K) {
          if (!left) { cells = {0, odd_n}; r.loss = odd_n; n.half_of_sum(-odd_n); }
          else { cells = {0, 1}; r.gain = true; n.twice_plus(-2); }
        } else {
          if (!left) cells = {1, 0};
          else { cells = {0, 1}; r.gain = true; n.twice_plus(-1); }
        }
        r.to.x = x;
        r.to.n = n;
        r.to.mode = left;
        r.to.open = s.open;
        if (read_cells(r.to.open, cells, r.out)) all.push_back(r);
      }
    }
  }
  return all;
}

// Everything that can happen at token t.
static const vector<Step> &steps(const State &s, int t) {
  static unordered_map<int, vector<Step>> known;
  auto r = known.try_emplace(s.code() * 3 + t);
  if (r.second) r.first->second = work_out(s, t);
  return r.first->second;
}

struct Edge {
  int token, to, flags;
  bool operator<(const Edge &o) const { return tie(token, to, flags) < tie(o.token, o.to, o.flags); }
  bool operator==(const Edge &o) const { return token == o.token && to == o.to && flags == o.flags; }
};
typedef vector<vector<Edge>> Graph;

static void tidy(Graph &g) {
  for (auto &v : g) { sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end()); }
}

// Tarjan, without recursion
static vector<int> components(const Graph &g, int &count) {
  int n = g.size(), time = 0;
  vector<int> low(n), num(n, -1), comp(n, -1), stack;
  vector<pair<int, size_t>> calls;
  count = 0;
  for (int r = 0; r < n; r++) {
    if (num[r] >= 0) continue;
    calls.push_back({r, 0});
    num[r] = low[r] = time++;
    stack.push_back(r);
    while (!calls.empty()) {
      int u = calls.back().first;
      if (calls.back().second < g[u].size()) {
        int v = g[u][calls.back().second++].to;
        if (num[v] < 0) {
          num[v] = low[v] = time++;
          stack.push_back(v);
          calls.push_back({v, 0});
        } else if (comp[v] < 0) low[u] = min(low[u], num[v]);
        continue;
      }
      if (low[u] == num[u]) {
        while (stack.back() != u) { comp[stack.back()] = count; stack.pop_back(); }
        stack.pop_back();
        comp[u] = count++;
      }
      calls.pop_back();
      if (!calls.empty()) low[calls.back().first] = min(low[calls.back().first], low[u]);
    }
  }
  return comp;
}

static Graph lossy_parts(const Graph &g) {
  int count, m = 0;
  vector<int> comp = components(g, count), flags(count), name(g.size(), -1);
  for (size_t u = 0; u < g.size(); u++) for (auto &e : g[u]) if (comp[u] == comp[e.to]) flags[comp[u]] |= e.flags;
  for (size_t u = 0; u < g.size(); u++) if (flags[comp[u]] == (LOSS | LOW)) name[u] = m++;
  Graph out(m);
  for (size_t u = 0; u < g.size(); u++) if (name[u] >= 0)
    for (auto &e : g[u]) if (comp[e.to] == comp[u]) out[name[u]].push_back({e.token, name[e.to], e.flags});
  tidy(out);
  return out;
}

// Join states with the same future (bisimulation).
static Graph join(const Graph &g) {
  vector<int> cls(g.size(), 0);
  size_t count = 1;
  for (;;) {
    map<vector<int>, int> seen;
    vector<int> next(g.size());
    for (size_t u = 0; u < g.size(); u++) {
      vector<Edge> e = g[u];
      for (auto &a : e) a.to = cls[a.to];
      sort(e.begin(), e.end());
      e.erase(unique(e.begin(), e.end()), e.end());
      vector<int> key{cls[u]};
      for (auto &a : e) key.insert(key.end(), {a.token, a.to, a.flags});
      next[u] = seen.emplace(key, seen.size()).first->second;
    }
    cls = next;
    if (seen.size() == count) break;
    count = seen.size();
  }
  Graph out(count);
  for (size_t u = 0; u < g.size(); u++) for (auto &e : g[u]) out[cls[u]].push_back({e.token, cls[e.to], e.flags});
  tidy(out);
  return out;
}

static Graph reversed(const Graph &g) {
  Graph out(g.size());
  for (size_t u = 0; u < g.size(); u++) for (auto &e : g[u]) out[e.to].push_back({e.token, (int)u, e.flags});
  tidy(out);
  return out;
}

struct Builder {
  unordered_map<uint64_t, int> index;
  vector<pair<State, int>> states;
  Graph g;
  int at(const State &s, int other) {
    auto r = index.emplace((uint64_t)s.code() << 32 | (uint32_t)other, states.size());
    if (r.second) { states.push_back({s, other}); g.emplace_back(); }
    return r.first->second;
  }
  void add(int u, int token, const State &s, int other, int flags) {
    int to = at(s, other);
    g[u].push_back({token, to, flags});
  }
  void start(int others) {
    for (int o = 0; o < others; o++) for (int mode = 0; mode < 2; mode++) for (int open = 0; open < 3; open++) {
      State s;
      s.mode = mode;
      s.open = open;
      at(s, o);
    }
  }
};

static Graph last_round() {
  Builder b;
  b.start(HIGH + 2);                                         // HIGH + 1 = higher
  for (size_t u = 0; u < b.states.size(); u++) {
    auto [s, h] = b.states[u];
    for (int t : {V, K, Q}) {
      vector<int> next;
      if (t == V) next = {min(h + 1, HIGH + 1)};
      else if (h == HIGH + 1) next = {HIGH, HIGH + 1};
      else if (h) next = {h - 1};
      for (int h2 : next) for (auto &r : steps(s, t))
        if (!r.gain) b.add(u, t, r.to, h2, (r.loss ? LOSS : 0) | (h ? 0 : LOW));
    }
  }
  return b.g;
}

static Graph round_before(const Graph &a, size_t &size) {
  Builder b;
  b.start(a.size());
  for (size_t u = 0; u < b.states.size(); u++) {
    auto [s, p] = b.states[u];
    for (int t : {V, K, Q}) for (auto &r : steps(s, t)) {
      if (r.gain) continue;
      vector<pair<int, int>> ends{{p, 0}};
      for (int o : r.out) {
        vector<pair<int, int>> next;
        for (auto [q, f] : ends) for (auto &e : a[q]) if (e.token == o) next.push_back({e.to, f | e.flags});
        ends = next;
      }
      for (auto [q, f] : ends) b.add(u, t, r.to, q, f);
    }
  }
  size = b.states.size();
  return b.g;
}

static void run(int J) {
  Graph a;
  for (int j = 0; j <= J; j++) {
    size_t size = 0, edges = 0;
    Graph g = j ? round_before(a, size) : last_round();
    a = join(lossy_parts(g));
    a = reversed(join(reversed(a)));
    for (auto &v : a) edges += v.size();
    printf("A_%d: %zu states before, %zu states and %zu edges after\n", j, g.size(), a.size(), edges);
    fflush(stdout);
    if (a.empty()) {
      printf("empty: no such stretch has gone %d rounds in a row without a gain\n", j + 1);
      return;
    }
  }
}

// One whole round of w by the rules; false if a V gets no call or the numbers get too big.
struct Whole { vector<int> next, cells_before; vector<bool> loss, gain; };   // cells_before[i]: written in front of token i
static bool whole_round(const vector<int> &w, Whole &r) {
  typedef unsigned __int128 u128;
  vector<int> now, cells{1, 1, 0};
  u128 x = 0, n = 2;
  for (size_t i = 0; i < w.size() + 200; i++) {
    int t = i < w.size() ? w[i] : K, odd = x & 1;
    if (x >> 120) return false;
    if (t == V) { now.push_back(V); x = 2 * x + 1; }
    else { now.push_back((t == K) == !odd ? K : Q); x = t == Q ? (x + 1) / 2 : x / 2; }
  }
  vector<int> mode(now.size() + 1);
  for (size_t i = now.size(); i-- > 0;) mode[i] = now[i] == Q && !mode[i + 1];
  r = {};
  for (size_t i = 0; i < w.size(); i++) {
    if (!n || n >> 120) return false;
    int left = mode[i + 1], odd = n & 1;
    r.cells_before.push_back(cells.size());
    r.gain.push_back(now[i] != V && left);
    r.loss.push_back(now[i] == V ? left && !odd : now[i] == K && !left && odd);
    vector<int> c;
    if (now[i] == V) { c = left ? vector<int>{0, !odd, 0, 1} : vector<int>{0, 1, 1, 0}; n = left ? n - !odd : 2 * n; }
    else if (now[i] == K) { c = left ? vector<int>{0, 1} : vector<int>{0, odd}; n = left ? 2 * n - 2 : n / 2; }
    else { c = left ? vector<int>{0, 1} : vector<int>{1, 0}; n = left ? 2 * n - 1 : n; }
    cells.insert(cells.end(), c.begin(), c.end());
  }
  int open = cells[0];
  return read_cells(open, vector<int>(cells.begin() + 1, cells.end()), r.next);
}

// Every whole round must be one of the automaton's runs, with the same losses, gains and new tokens, from every place in the word.
static void check(int words, int seed) {
  mt19937 g(seed);
  int done = 0;
  long tokens = 0;
  while (done < words) {
    vector<int> w;
    for (int i = 0, h = 0, len = 10 + g() % 60; i < len; i++) {
      int t = h < 3 || g() % 2 ? V : 1 + g() % 2;
      h += t == V ? 1 : -1;
      w.push_back(t);
    }
    Whole r;
    if (!whole_round(w, r)) continue;
    done++;
    for (size_t from = 0; from < w.size(); from += 1 + g() % 9) {
      struct At { State s; size_t out; };
      vector<At> now;
      size_t outs = r.next.size();
      for (int mode = 0; mode < 2; mode++) for (int open = 0; open < 3; open++) {
        size_t o = 0;                                        // tokens read from the cells in front of this place
        for (int left = r.cells_before[from] - (open == 2 ? 3 : 1); left > 0 && o < outs; o++) left -= r.next[o] == V ? 4 : 2;
        State s;
        s.mode = mode;
        s.open = open;
        now.push_back({s, o});
      }
      for (size_t i = from; i < w.size(); i++) {
        map<pair<int, size_t>, At> next;
        for (auto &a : now) for (auto &st : steps(a.s, w[i])) {
          if (st.loss != r.loss[i] || st.gain != r.gain[i] || a.out + st.out.size() > outs) continue;
          if (!equal(st.out.begin(), st.out.end(), r.next.begin() + a.out)) continue;
          size_t o = a.out + st.out.size();
          next.insert({{st.to.code(), o}, {st.to, o}});
        }
        now.clear();
        for (auto &e : next) now.push_back(e.second);
        tokens++;
      }
      bool ends = false;
      for (auto &a : now) ends = ends || a.out == outs;
      if (!ends) { puts("a round is missing from the automaton"); exit(1); }
    }
  }
  printf("%d words, %ld token steps: every round is a run of the automaton\n", done, tokens);
}

int main(int c, char **v) {
  if ((c == 3 || c == 5) && !strcmp(v[1], "run")) {
    if (c == 5) { BITS = atoi(v[3]); HIGH = atoi(v[4]); }
    assert(BITS >= 1 && BITS <= 4 && HIGH >= 0);
    run(atoi(v[2]));
  } else if (c == 4 && !strcmp(v[1], "check")) check(atoi(v[2]), atoi(v[3]));
  else puts("stretches run J [BITS HIGH] | check WORDS SEED");
}
