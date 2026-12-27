// How much weight can a piece of a round word have if none of its tokens gained in the last ROUNDS rounds?
// Exact for pieces of every length: a complete search over a finite automaton that allows more than the machine does.
//
//   weight12 run ROUNDS EXACT ALLOWED    e.g. run 12 3 64; prints "proved" if the bound ALLOWED closes on itself
//   weight12 fall ROUNDS EXACT ALLOWED   the same for pieces that were part of a last fall (no V) 1, 2, ..., ROUNDS rounds ago
//   weight12 law                         the height law below, for every state of the one-round automaton
//   weight12 check WORDS SEED            the bound, and the height law it is used with, on random words
//
// Weights as in py/weights.py: a K or Q weighs 2^-h, h the height of the path behind it; a K directly behind a V that directly
// follows a K or Q weighs nothing.  Heights are counted from the lowest one of the piece.  Claim: the weight is at most ALLOWED.
//
// Induction over the length of the piece.  Heights 0 ... EXACT are followed exactly.  A part of the piece above height EXACT is
// itself a piece without a gain whose lowest height is at least EXACT + 1, so it weighs at most ALLOWED * 2^-(EXACT + 1).  So
//   weight <= (heaviest run of the automaton: tokens ending at height <= EXACT, and ALLOWED * 2^-(EXACT + 1) for each return to
//             height EXACT from above) + ALLOWED * 2^-(EXACT + 1) for a part that does not return;
// a return directly after a V costs nothing, because there was no token in between.  If this is at most ALLOWED, the claim holds.
//
// Automata as in stretches.cpp: A_0 reads the last round word, A_(j+1) reads the words without a gain whose next word A_j reads.
// The weights sit on the edges.  States that no start reaches or behind which no weight follows are dropped; states with the
// same future, or the same past, are joined.  The classes are found with hash values, then every joining is checked edge by edge.
// Height law: the path behind a new token is never below the lower end of the old token that completes it, plus 3 for every gain
// in front of that one.  So behind k gains, in any of the rounds, everything is at least 3 k higher than it was.
#define main stretches_main
#include <cmath>
#include "stretches.cpp"
#undef main

namespace weighted {
static int EXACT = 3, ALLOWED = 64;                          // unit of all weights below: 2^-(EXACT + 1)

struct Edge {
  int to, weight, token;
  bool operator<(const Edge &o) const { return tie(token, to, weight) < tie(o.token, o.to, o.weight); }
  bool operator==(const Edge &o) const { return token == o.token && to == o.to && weight == o.weight; }
};
struct Graph {
  vector<vector<Edge>> out;
  vector<char> start;
  int add(bool s) { out.emplace_back(); start.push_back(s); return out.size() - 1; }
};

// Of edges that differ only in weight, the heaviest stays.
static void tidy(vector<Edge> &v) {
  sort(v.begin(), v.end());
  size_t k = 0;
  for (size_t i = 0; i < v.size(); i++)
    if (i + 1 == v.size() || v[i].token != v[i + 1].token || v[i].to != v[i + 1].to) v[k++] = v[i];
  v.resize(k);
}

static Graph last_word() {
  int top = EXACT + 3;                                       // top stands for EXACT + 3 or higher
  Graph g;
  for (int i = 0; i < 3 * (top + 1); i++) g.add(true);
  for (int h = 0; h <= top; h++) for (int before = 0; before < 3; before++) for (int t : {V, K, Q}) {   // before: closer, closer V, V V
    vector<int> next;
    if (t == V) next = {min(h + 1, top)};
    else if (h == top) next = {top - 1, top};
    else if (h) next = {h - 1};
    for (int h2 : next) {
      int weight = 0;
      if (t != V && !(t == K && before == 1) && h2 <= EXACT) weight += 1 << (EXACT + 1 - h2);
      if (t != V && h == EXACT + 1 && before == 0) weight += ALLOWED;
      g.out[3 * h + before].push_back({3 * h2 + (t != V ? 0 : before == 0 ? 1 : 2), weight, t});
    }
  }
  return g;
}

static Graph round_before(const Graph &a, bool fall = false) {      // fall: words without V
  Graph b;
  vector<pair<State, int>> states;
  unordered_map<uint64_t, int> index;
  auto at = [&](const State &s, int other, bool start) {
    auto r = index.emplace((uint64_t)s.code() << 32 | (uint32_t)other, states.size());
    if (r.second) { states.push_back({s, other}); b.add(start); }
    return r.first->second;
  };
  for (size_t o = 0; o < a.out.size(); o++) if (a.start[o])
    for (int mode = 0; mode < 2; mode++) for (int open = 0; open < 3; open++) {
      State s;
      s.mode = mode;
      s.open = open;
      at(s, o, true);
    }
  for (size_t u = 0; u < states.size(); u++) {
    auto [s, p] = states[u];
    for (int t : {V, K, Q}) for (auto &r : steps(s, t)) {
      if (r.gain || (fall && t == V)) continue;
      vector<pair<int, int>> ends{{p, 0}};
      for (int o : r.out) {
        vector<pair<int, int>> next;
        for (auto [q, w] : ends) for (auto &e : a.out[q]) if (e.token == o) next.push_back({e.to, w + e.weight});
        ends = next;
      }
      for (auto [q, w] : ends) {
        int to = at(r.to, q, false);
        b.out[u].push_back({to, w, t});
      }
    }
    tidy(b.out[u]);
  }
  return b;
}

// The heaviest run from a start, or -1 if a cycle has weight.  Keeps the states that a start reaches and that have weight to come.
static Graph trim(const Graph &g, long &heaviest) {
  int n = g.out.size(), count;
  vector<char> reached = g.start;
  vector<int> todo;
  for (int u = 0; u < n; u++) if (reached[u]) todo.push_back(u);
  while (!todo.empty()) {
    int u = todo.back();
    todo.pop_back();
    for (auto &e : g.out[u]) if (!reached[e.to]) { reached[e.to] = 1; todo.push_back(e.to); }
  }
  ::Graph plain(n);
  for (int u = 0; u < n; u++) for (auto &e : g.out[u]) plain[u].push_back({e.token, e.to, 0});
  vector<int> comp = components(plain, count), order;        // a component is numbered after the ones it leads to
  ::Graph().swap(plain);
  for (int u = 0; u < n; u++) if (reached[u]) order.push_back(u);
  stable_sort(order.begin(), order.end(), [&](int a, int b) { return comp[a] < comp[b]; });
  const long endless = 1L << 50;
  vector<long> to_come(count);
  for (int u : order) for (auto &e : g.out[u]) {
    long w = comp[e.to] == comp[u] ? (e.weight ? endless : 0) : to_come[comp[e.to]] + e.weight;
    to_come[comp[u]] = min(endless, max(to_come[comp[u]], w));
  }
  heaviest = 0;
  vector<int> name(n, -1);
  Graph r;
  for (int u = 0; u < n; u++) if (reached[u]) {
    if (g.start[u]) heaviest = max(heaviest, to_come[comp[u]]);
    if (to_come[comp[u]]) name[u] = r.add(g.start[u]);
  }
  if (heaviest == endless) heaviest = -1;
  int end = r.add(false);                                    // stands for all states with no weight to come
  for (int u = 0; u < n; u++) if (name[u] >= 0) {
    auto &v = r.out[name[u]];
    for (auto &e : g.out[u]) {
      if (name[e.to] >= 0) v.push_back({name[e.to], e.weight, e.token});
      else if (e.weight) v.push_back({end, e.weight, e.token});
    }
    tidy(v);
  }
  return r;
}

static uint64_t mix(uint64_t x) {
  x = (x ^ x >> 33) * 0xff51afd7ed558ccdULL;
  x = (x ^ x >> 33) * 0xc4ceb9fe1a85ec53ULL;
  return x ^ x >> 33;
}

static vector<vector<Edge>> turned(const Graph &g) {
  vector<vector<Edge>> in(g.out.size());
  for (size_t u = 0; u < g.out.size(); u++) for (auto &e : g.out[u]) in[e.to].push_back({(int)u, e.weight, e.token});
  return in;
}

// Joins states with the same future (past = false), or with the same past and the same start flag.
static Graph join(const Graph &g, bool past) {
  size_t n = g.out.size(), count = 0;
  vector<vector<Edge>> in;
  if (past) in = turned(g);
  const auto &edges = past ? in : g.out;
  vector<uint64_t> value(n), next(n), h;
  for (size_t u = 0; u < n; u++) value[u] = past && g.start[u] ? 2 : 1;
  for (;;) {
    for (size_t u = 0; u < n; u++) {
      h.clear();
      for (auto &e : edges[u]) h.push_back(mix(value[e.to] + mix(e.weight * 4L + e.token + 77)));
      sort(h.begin(), h.end());
      h.erase(unique(h.begin(), h.end()), h.end());
      uint64_t s = mix(value[u] + 5);
      for (uint64_t x : h) s = mix(s * 31 + x);
      next[u] = s;
    }
    value = next;
    sort(next.begin(), next.end());
    size_t c = unique(next.begin(), next.end()) - next.begin();
    if (c == count) break;
    count = c;
  }
  unordered_map<uint64_t, int> index;
  vector<int> name(n), first;
  Graph r;
  for (size_t u = 0; u < n; u++) {
    auto a = index.emplace(value[u], first.size());
    if (a.second) { first.push_back(u); r.add(false); }
    name[u] = a.first->second;
    if (g.start[u]) r.start[name[u]] = 1;
  }
  // exact check: all members of a class have the same edges to classes
  auto to_classes = [&](size_t u) {
    vector<Edge> v = edges[u];
    for (auto &e : v) e.to = name[e.to];
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
    return v;
  };
  vector<vector<Edge>> of_class(first.size());
  for (size_t c = 0; c < first.size(); c++) of_class[c] = to_classes(first[c]);
  for (size_t u = 0; u < n; u++)
    if (to_classes(u) != of_class[name[u]] || (past && g.start[u] != g.start[first[name[u]]])) { puts("two hash values agree by accident"); exit(1); }
  for (size_t c = 0; c < first.size(); c++) for (auto &e : of_class[c]) {
    if (past) r.out[e.to].push_back({(int)c, e.weight, e.token});
    else r.out[c].push_back(e);
  }
  for (auto &v : r.out) tidy(v);
  return r;
}

static void run(int rounds, bool fall) {
  Graph a;
  long heaviest = 0, unit = 2 << EXACT;
  for (int j = 0; j <= rounds; j++) {
    if (fall && j) {                                         // the first of the j rounds reads a fall
      trim(round_before(a, true), heaviest);
      bool closes = heaviest >= 0 && heaviest + ALLOWED <= ALLOWED * unit;
      printf("%2d rounds after a fall: %s, at most %.4f\n", j, closes ? "proved" : "not proved", (double)(heaviest + ALLOWED) / unit);
      fflush(stdout);
      if (j == rounds) return;
    }
    Graph g = j ? round_before(a) : last_word();
    size_t built = g.out.size(), edges = 0, size;
    a = trim(g, heaviest);
    g = Graph();
    do {
      size = a.out.size();
      a = join(join(a, false), true);
    } while (a.out.size() < size);
    for (auto &v : a.out) edges += v.size();
    if (fall) continue;
    printf("A_%d: %zu states built, %zu states and %zu edges kept, ", j, built, a.out.size(), edges);
    if (heaviest < 0) puts("a cycle has weight");
    else printf("heaviest run %.4f\n", (double)heaviest / (2 << EXACT));
    fflush(stdout);
  }
  if (heaviest < 0) { puts("not proved: a piece without a gain could collect weight without end"); return; }
  long bound = heaviest + ALLOWED;
  printf("%s: a piece without a gain in %d rounds weighs at most %.4f, if shorter ones weigh at most %d\n",
         bound <= ALLOWED * unit ? "proved" : "not proved", rounds, (double)bound / unit, ALLOWED);
}

// new height - old height - 3 * gains at the end of an old token depends only on the mode and the unread cells
static int offset(const State &s) { return s.mode ? (s.open == 2 ? 0 : -1) : (s.open == 2 ? 0 : 2); }

static void law() {
  unordered_map<int, State> seen;
  vector<State> todo;
  int lowest = 9;
  for (int mode = 0; mode < 2; mode++) for (int open = 0; open < 3; open++) {
    State s;
    s.mode = mode;
    s.open = open;
    if (!mode || open) todo.push_back(s);                    // a token that answers B is a Q, and then no single 0 is left over (checked below)
  }
  while (!todo.empty()) {
    State s = todo.back();
    todo.pop_back();
    if (!seen.emplace(s.code(), s).second) continue;
    for (int t : {V, K, Q}) for (auto &r : steps(s, t)) {
      int step = t == V ? 1 : -1, h = offset(s);
      for (int o : r.out) {
        h += o == V ? 1 : -1;
        lowest = min(lowest, h - min(0, step));
      }
      if (h != step + (r.gain ? 3 : 0) + offset(r.to) || (r.to.mode && !r.to.open)) { puts("the law fails"); exit(1); }
      todo.push_back(r.to);
    }
  }
  printf("%zu states: a new token never ends lower than %d above the lower end of its old token\n", seen.size(), lowest);
}

static bool light(const vector<int> &w, size_t i) { return w[i] == K && i >= 2 && w[i - 1] == V && w[i - 2] != V; }

// Real words, 12 rounds.  A token of round r + 1 comes from the token of round r that completes it.
static void check(int words, int seed) {
  const int ROUNDS = 12;
  mt19937 rng(seed);
  double heaviest = 0;
  long pieces = 0, tokens = 0;
  int done = 0, lowest = 0;
  while (done < words) {
    vector<int> w;
    int copies = rng() % 3 ? 1 : 1 + rng() % 6, height = 20;
    vector<int> pattern;
    for (int i = 0, h = 0, len = 4 + rng() % 60; i < len || h; i++) {
      int t = !h || (i < len && rng() % 2) ? V : 1 + rng() % 2;
      h += t == V ? 1 : -1;
      pattern.push_back(t);
    }
    w.assign(height, V);
    for (int i = 0; i < copies; i++) w.insert(w.end(), pattern.begin(), pattern.end());
    vector<int> h0{0}, gains(w.size());                      // gains[i]: gains in all rounds in front of the origin of token i
    vector<int> origin(w.size());
    for (size_t i = 0; i < w.size(); i++) { origin[i] = i; h0.push_back(h0.back() + (w[i] == V ? 1 : -1)); }
    vector<int> gain_at(w.size() + 1), last = w;
    bool good = true;
    for (int r = 0; r < ROUNDS && good; r++) {
      Whole whole;
      good = whole_round(last, whole);
      if (!good) break;
      vector<int> next_origin;
      for (size_t i = 0, o = 0, end = 0; i < last.size(); i++) {
        if (whole.gain[i]) gain_at[origin[i]]++;
        size_t cells = i + 1 < last.size() ? whole.cells_before[i + 1] : whole.cells_before[i] + (last[i] == V ? 4 : 2);
        while (o < whole.next.size() && end + (whole.next[o] == V ? 4 : 2) <= cells) {
          end += whole.next[o++] == V ? 4 : 2;
          next_origin.push_back(origin[i]);
        }
      }
      last = whole.next;
      last.resize(next_origin.size());
      origin = next_origin;
    }
    if (!good) continue;
    done++;
    vector<int> before(w.size() + 1);
    for (size_t i = 0; i < w.size(); i++) before[i + 1] = before[i] + gain_at[i];
    // pieces: tokens of the last word whose origins have no gain; the weight of every run of them from its first token on
    int h = 0;
    for (size_t i = 0; i < last.size();) {
      if (gain_at[origin[i]]) { h += last[i++] == V ? 1 : -1; continue; }
      int low = h;
      double weight = 0;
      size_t j = i;
      for (; j < last.size() && !gain_at[origin[j]] && before[origin[j]] == before[origin[i]]; j++) {
        h += last[j] == V ? 1 : -1;
        low = min(low, h);
        if (last[j] != V && !light(last, j)) weight += pow(0.5, h);
        int base = min(h0[origin[j]], h0[origin[j] + 1]) + 3 * before[origin[j]];
        lowest = min(lowest, h - base);
        tokens++;
      }
      heaviest = max(heaviest, weight * pow(2, low));
      pieces++;
      i = j;
    }
  }
  printf("%d words, %ld pieces, %ld tokens: heaviest piece %.4f, lowest token %d against the height law\n", done, pieces, tokens, heaviest, lowest);
}
}  // namespace weighted

int main(int c, char **v) {
  if (c == 5 && (!strcmp(v[1], "run") || !strcmp(v[1], "fall"))) {
    weighted::EXACT = atoi(v[3]);
    weighted::ALLOWED = atoi(v[4]);
    weighted::run(atoi(v[2]), !strcmp(v[1], "fall"));
  } else if (c == 2 && !strcmp(v[1], "law")) weighted::law();
  else if (c == 4 && !strcmp(v[1], "check")) weighted::check(atoi(v[2]), atoi(v[3]));
  else puts("weight12 run | fall ROUNDS EXACT ALLOWED | law | check WORDS SEED");
}
