// Forward closure of a set of words under the trip map (py/stack.py), as finite automata.
// Each round: L := merge_k(L u trip(L)). merge_k joins automaton states that accept the same continuations of up to
// k entries, so the set can only grow; k = -1 merges nothing (exact set after r trips). A round that finds no new word
// would prove that no word of the start set halts. None of the settings tried gets there (../STACK.md).
//   g++ -O2 -std=c++17 -o forward forward.cpp
//   ./forward K ROUNDS START MAXSTATES     START 0: the word 2 1 3 of the blank-tape run; 1: c = 1..4, then 1, 3, 4
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
const int A = 16, PC = 12;
typedef vector<int> VI;
typedef unsigned long long u64;
struct VH {
  size_t operator()(const VI &v) const {
    u64 h = 1469598103934665603ull;
    for (int x : v) {
      h ^= x + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
      h *= 1099511628211ull;
    }
    return h;
  }
};
struct Dfa {
  vector<array<int, A>> t;
  vector<char> acc;
}; // -1 = none
struct St {
  int k, p, x;
};
enum { I, W, S, Z, ZZ, K, END };
static int code(St s) { return s.k == K ? 1 : s.k == I ? 0 : 2 + (s.k - 1) * ((PC + 1) * 24) + s.p * 24 + s.x; }
static bool over = false;
static void blk(VI &o, int x, int &p) {
  if (x == 1) {
    p += 3;
    if (p > PC) over = true;
    return;
  }
  size_t s = o.size();
  if (x % 2 == 0) o.insert(o.end(), x / 2, 1);
  else {
    o.push_back(2);
    o.insert(o.end(), (x - 3) / 2, 1);
  }
  o[s] += p;
  p = 2;
}
// a=-1: end. returns 0 ok,1 halt,2 none
static int tr(St s, int a, VI &o, St &n) {
  int p = s.p, x = s.x;
  switch (s.k) {
  case I:
    if (a <= 0) return 2;
    n = {S, 0, a};
    return 0;
  case W:
    if (a < 0) {
      blk(o, 2, p);
      o.push_back(1 + p);
      n = {END, 0, 0};
    } else n = {S, p, a + 1};
    return 0;
  case S:
    if (a == 0) {
      n = {Z, p, x};
      return 0;
    }
    if (a < 0) {
      blk(o, x + 1, p);
      o.push_back(1 + p);
      n = {END, 0, 0};
      return 0;
    }
    blk(o, x, p);
    if (a == 1) {
      n = {W, p, 0};
      return 0;
    }
    o.push_back(1 + p);
    o.push_back(a - 2);
    n = {K, 0, 0};
    return 0;
  case Z:
    if (a < 0) {
      blk(o, x + 1, p);
      o.push_back(1 + p);
      n = {END, 0, 0};
      return 0;
    }
    if (a >= 1) {
      blk(o, x + 3, p);
      o.push_back(a);
      n = {K, 0, 0};
      return 0;
    }
    n = {ZZ, p, x};
    return 0;
  case ZZ:
    if (a >= 1) return 1;
    blk(o, x + 1, p);
    o.push_back(1 + p);
    n = {a < 0 ? END : K, 0, 0};
    return 0;
  case K:
    if (a < 0) n = {END, 0, 0};
    else {
      o.push_back(a);
      n = {K, 0, 0};
    }
    return 0;
  }
  return 2;
}
static VI fut(const Dfa &D, int k) {
  int n = D.t.size();
  VI c(n);
  for (int i = 0; i < n; i++) c[i] = D.acc[i];
  size_t cnt = 0;
  for (int r = 0; k < 0 || r < k; r++) {
    unordered_map<VI, int, VH> m;
    VI d(n);
    VI key(A + 1);
    for (int i = 0; i < n; i++) {
      key[0] = c[i];
      for (int a = 0; a < A; a++) key[a + 1] = D.t[i][a] < 0 ? -1 : c[D.t[i][a]];
      d[i] = m.emplace(key, m.size()).first->second;
    }
    c.swap(d);
    if (k < 0 && m.size() == cnt) break;
    cnt = m.size();
  }
  return c;
}
struct Nfa {
  vector<array<VI, A>> t;
  vector<char> acc;
  VI init;
  int add() {
    t.emplace_back();
    acc.push_back(0);
    return t.size() - 1;
  }
};
static size_t LIM;
static bool det(const Nfa &N, Dfa &D) {
  unordered_map<VI, int, VH> id;
  vector<const VI *> q;
  D.t.clear();
  D.acc.clear();
  auto get = [&](VI &v) {
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
    auto r = id.emplace(v, (int)q.size());
    if (r.second) q.push_back(&r.first->first);
    return r.first->second;
  };
  VI i0 = N.init;
  get(i0);
  for (size_t i = 0; i < q.size(); i++) {
    if (q.size() > LIM) return false;
    const VI &s = *q[i];
    array<int, A> r;
    char ac = 0;
    for (int x : s) ac |= N.acc[x];
    for (int a = 0; a < A; a++) {
      VI v;
      for (int x : s) v.insert(v.end(), N.t[x][a].begin(), N.t[x][a].end());
      r[a] = v.empty() ? -1 : get(v);
    }
    D.t.push_back(r);
    D.acc.push_back(ac);
  }
  return true;
}
static Dfa trimq(const Dfa &D) { // drop dead states, keep order by bfs
  int n = D.t.size();
  vector<VI> rev(n);
  for (int i = 0; i < n; i++)
    for (int a = 0; a < A; a++)
      if (D.t[i][a] >= 0) rev[D.t[i][a]].push_back(i);
  vector<char> lv(n, 0);
  VI st;
  for (int i = 0; i < n; i++)
    if (D.acc[i]) {
      lv[i] = 1;
      st.push_back(i);
    }
  while (st.size()) {
    int x = st.back();
    st.pop_back();
    for (int y : rev[x])
      if (!lv[y]) {
        lv[y] = 1;
        st.push_back(y);
      }
  }
  VI id(n, -1), q;
  id[0] = 0;
  q.push_back(0);
  Dfa R;
  for (size_t i = 0; i < q.size(); i++) {
    array<int, A> r;
    for (int a = 0; a < A; a++) {
      int j = D.t[q[i]][a];
      if (j < 0 || !lv[j]) {
        r[a] = -1;
        continue;
      }
      if (id[j] < 0) {
        id[j] = q.size();
        q.push_back(j);
      }
      r[a] = id[j];
    }
    R.t.push_back(r);
    R.acc.push_back(D.acc[q[i]]);
  }
  return R;
}
static bool quot(const Dfa &D, const VI &c, Dfa &R) {
  Nfa N;
  int m = *max_element(c.begin(), c.end()) + 1;
  for (int i = 0; i < m; i++) N.add();
  for (size_t i = 0; i < D.t.size(); i++) {
    if (D.acc[i]) N.acc[c[i]] = 1;
    for (int a = 0; a < A; a++)
      if (D.t[i][a] >= 0) N.t[c[i]][a].push_back(c[D.t[i][a]]);
  }
  for (auto &r : N.t)
    for (auto &v : r) {
      sort(v.begin(), v.end());
      v.erase(unique(v.begin(), v.end()), v.end());
    }
  N.init = {c[0]};
  return det(N, R);
}
static bool mini(const Dfa &D, Dfa &R) {
  Dfa T = trimq(D);
  Dfa Q;
  if (!quot(T, fut(T, -1), Q)) return false;
  R = trimq(Q);
  return true;
}
int main(int ac, char **av) {
  int k = atoi(av[1]), R = atoi(av[2]), st = atoi(av[3]);
  LIM = atol(av[4]);
  bool q = ac > 5;
  Dfa D;
  array<int, A> no;
  no.fill(-1);
  if (st == 0) {
    D.t.assign(4, no);
    D.acc = {0, 0, 0, 1};
    D.t[0][2] = 1;
    D.t[1][1] = 2;
    D.t[2][3] = 3;
  } else {
    D.t.assign(2, no);
    D.acc = {0, 1};
    for (int c = 1; c <= (st == 1 ? 4 : 5); c++) D.t[0][c] = 1;
    D.t[1][1] = D.t[1][3] = D.t[1][4] = 1;
  }
  auto t0 = chrono::steady_clock::now();
  for (int r = 1; r <= R; r++) {
    // image NFA with eps handled by closure
    Nfa N;
    vector<VI> eps;
    auto add = [&]() {
      eps.emplace_back();
      return N.add();
    };
    map<pair<int, int>, int> id;
    vector<pair<pair<int, St>, int>> q2;
    vector<pair<int, int>> par;
    int F = add();
    N.acc[F] = 1;
    auto node = [&](int d, St s, int from, int l) {
      auto key = make_pair(d, code(s));
      auto it = id.find(key);
      if (it != id.end()) return it->second;
      int x = add();
      id[key] = x;
      q2.push_back({{d, s}, x});
      par.push_back({from, l});
      return x;
    };
    auto edge = [&](int u, const VI &o, int v) {
      if (o.empty()) {
        eps[u].push_back(v);
        return;
      }
      int c = u;
      for (size_t i = 0; i < o.size(); i++) {
        int nx = i + 1 == o.size() ? v : add();
        if (o[i] >= A) {
          over = true;
          return;
        }
        N.t[c][o[i]].push_back(nx);
        c = nx;
      }
    };
    int s0 = node(0, {I, 0, 0}, -1, 0);
    for (size_t i = 0; i < q2.size(); i++) {
      int d = q2[i].first.first;
      St s = q2[i].first.second;
      int u = q2[i].second;
      for (int a = -1; a < A; a++) {
        if (a < 0 ? !D.acc[d] : D.t[d][a] < 0) continue;
        VI o;
        St n;
        int e = tr(s, a, o, n);
        if (e == 2) continue;
        if (e == 1) {
          string w(1, '0' + a);
          for (int x = i; par[x].first >= 0; x = par[x].first) w = char('0' + par[x].second) + w;
          printf("round %d: possible HALT %s\n", r, w.c_str());
          return 0;
        }
        if (over) {
          printf("round %d: entry or pending too large\n", r);
          return 0;
        }
        edge(u, o, n.k == END ? F : node(D.t[d][a < 0 ? 0 : a], n, i, a));
        if (over) {
          printf("round %d: entry too large\n", r);
          return 0;
        }
      }
    }
    int n = N.t.size();
    vector<VI> clo(n);
    vector<int> mk(n, -1);
    for (int i = 0; i < n; i++) {
      VI s{i};
      mk[i] = i;
      for (size_t j = 0; j < s.size(); j++)
        for (int y : eps[s[j]])
          if (mk[y] != i) {
            mk[y] = i;
            s.push_back(y);
          }
      clo[i] = s;
    }
    Nfa M;
    for (int i = 0; i < n; i++) M.add();
    for (int i = 0; i < n; i++)
      for (int y : clo[i]) {
        if (N.acc[y]) M.acc[i] = 1;
        for (int a = 0; a < A; a++) M.t[i][a].insert(M.t[i][a].end(), N.t[y][a].begin(), N.t[y][a].end());
      }
    bool ch = true;
    while (ch) {
      ch = false;
      for (int i = 0; i < n; i++)
        if (!M.acc[i])
          for (int y : M.t[i][0])
            if (M.acc[y]) {
              M.acc[i] = 1;
              ch = true;
              break;
            }
    }
    // forbid ending in 0: copy of every state entered by 0, not accepting
    Nfa P;
    for (int i = 0; i < 2 * n; i++) P.add();
    for (int i = 0; i < n; i++)
      for (int z = 0; z < 2; z++) {
        if (!z) P.acc[2 * i] = M.acc[i];
        for (int a = 0; a < A; a++)
          for (int y : M.t[i][a]) P.t[2 * i + z][a].push_back(2 * y + (a == 0));
      }
    int b = P.t.size();
    for (size_t i = 0; i < D.t.size(); i++) {
      int x = P.add();
      P.acc[x] = D.acc[i];
      for (int a = 0; a < A; a++)
        if (D.t[i][a] >= 0) P.t[x][a].push_back(b + D.t[i][a]);
    }
    P.init = {2 * s0, b};
    Dfa E, G, H;
    if (!det(P, E) || !mini(E, G)) {
      printf("round %d: too many states\n", r);
      return 0;
    }
    size_t ex = G.t.size();
    if (k > 0) {
      if (!quot(G, fut(G, k), E) || !mini(E, H)) {
        printf("round %d: too many states after merging %zu\n", r, ex);
        return 0;
      }
    } else H = G;
    double s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (!q || r % 5 == 0) {
      printf("%d %zu -> %zu %.0fs\n", r, ex, H.t.size(), s);
      fflush(stdout);
    }
    if (H.t == D.t && H.acc == D.acc) {
      printf("CLOSED with %zu states after %d rounds\n", D.t.size(), r);
      FILE *f = fopen(("closed_k" + to_string(k) + "_s" + to_string(st) + ".txt").c_str(), "w");
      for (size_t i = 0; i < D.t.size(); i++) {
        fprintf(f, "%d", D.acc[i]);
        for (int a = 0; a < A; a++) fprintf(f, " %d", D.t[i][a]);
        fprintf(f, "\n");
      }
      return 0;
    }
    D = H;
  }
}
