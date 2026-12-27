// Closure of the tidy states under the two-list machine, with shared summaries.
// A node is a state of the top frame: (flag, mode, list state q, r, z, b). flag 0: the frames below are any
// tidy stack or the endless zeros; flag 1: below is whatever was there when the frame was pushed. Edges stay
// inside one frame. Pushing a frame starts an entry node; its outcomes (ways to reach the frame below) are
// the outcome nodes reachable from it, found by strongly connected components; a return node joins the caller
// to what happens after them.
//   g++ -O3 -o shared shared.cpp; ./shared CAP T P SC F ND MAXNODES [N]   (parameters as in closure.cpp)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
typedef std::vector<int> V;
typedef unsigned long long U;
static int CAP, T, P, SC, F, ND, ZC = 4;
static const int M = 4, INF = 1000000;
static int ab(int v) { return v <= CAP ? v : CAP + 1 + (v - CAP - 1) % M; }
static int zc(int v) { return v >= INF / 2 ? INF : v <= ZC ? v : ZC + 1 + (v - ZC - 1) % 4; }
static void subc(int v, int k, V &o, int cap, int (*f)(int)) {
  o.clear();
  if (v >= INF) {
    o.push_back(INF);
    return;
  }
  for (int j = 0; j < (v > cap ? 3 : 1); j++)
    if (v + 4 * j - k >= 0) {
      int w = f(v + 4 * j - k);
      if (std::find(o.begin(), o.end(), w) == o.end())
        o.push_back(w);
    }
}
static void sub(int v, int k, V &o) { subc(v, k, o, CAP, ab); }
static void subz(int v, int k, V &o) { subc(v, k, o, ZC, zc); }
static int tok(int x) { return x <= SC ? x : SC + 1 + (x - SC - 1) % 4; }
static int tmod(int t) { return t % 4; }
struct H {
  size_t operator()(const V &v) const {
    size_t h = 1469598103934665603ULL;
    for (int x : v) {
      h ^= x + 77;
      h *= 1099511628211ULL;
      h ^= h >> 29;
    }
    return h;
  }
};
// ---- list automaton: [0, runs oldest..newest] exact, or [1, count, defects, newest F runs]
static std::unordered_map<V, int, H> qid;
static std::vector<V> qs;
static std::vector<std::vector<std::pair<int, int>>> pre;
static std::vector<std::vector<int>> waitq;
struct Pend {
  int n, x, p;
};
static std::vector<Pend> pend;
static V pm;
static int qget(const V &v) {
  auto it = qid.find(v);
  if (it != qid.end())
    return it->second;
  int i = qs.size();
  qid.emplace(v, i);
  qs.push_back(v);
  pre.push_back({});
  waitq.push_back({});
  return i;
}
static V delta(const V &v, int t) {
  V w;
  if (v[0] == 0 && (int)v.size() - 1 < T) {
    w = v;
    w.push_back(t);
    return w;
  }
  int c = 0, nd = 0;
  V win;
  if (v[0] == 0)
    win.assign(v.begin() + 1, v.end());
  else {
    c = v[1];
    nd = v[2];
    win.assign(v.begin() + 3, v.end());
  }
  win.push_back(t);
  while ((int)win.size() > F) {
    int y = win[0];
    win.erase(win.begin());
    if (tmod(y) != 1)
      nd = std::min(nd + 1, ND);
    c = (c + 1) % P;
  }
  w.push_back(1);
  w.push_back(c);
  w.push_back(nd);
  w.insert(w.end(), win.begin(), win.end());
  return w;
}
static int push(int p, int x) {
  x = ab(x);
  size_t i = (size_t)p * 64 + x;
  if (i >= pm.size())
    pm.resize((i + 64) * 2, -1);
  if (pm[i] >= 0)
    return pm[i];
  int q = qget(delta(V(qs[p]), tok(x)));
  pm[i] = q;
  pre[q].push_back({x, p});
  for (int n : waitq[q])
    pend.push_back({n, x, p});
  return q;
}
// ---- nodes
static std::vector<U> key;
static std::vector<int> par;
static std::vector<V> succ;
static std::vector<unsigned> ht(1 << 22, 0);
static size_t mix(U k) {
  k ^= k >> 31;
  k *= 0x9E3779B97F4A7C15ULL;
  k ^= k >> 29;
  k *= 0xBF58476D1CE4E5B9ULL;
  return k ^ (k >> 32);
}
static int find(U k) {
  size_t i = mix(k) & (ht.size() - 1);
  while (ht[i]) {
    if (key[ht[i] - 1] == k)
      return ht[i] - 1;
    i = (i + 1) & (ht.size() - 1);
  }
  return -1;
}
static int cur = -1;
static int intern(U k, bool &fresh) {
  if (key.size() * 2 > ht.size()) {
    std::vector<unsigned> o(ht.size() * 2, 0);
    ht.swap(o);
    for (size_t j = 0; j < key.size(); j++) {
      size_t i = mix(key[j]) & (ht.size() - 1);
      while (ht[i])
        i = (i + 1) & (ht.size() - 1);
      ht[i] = j + 1;
    }
  }
  size_t i = mix(k) & (ht.size() - 1);
  while (ht[i]) {
    if (key[ht[i] - 1] == k) {
      fresh = false;
      return ht[i] - 1;
    }
    i = (i + 1) & (ht.size() - 1);
  }
  key.push_back(k);
  par.push_back(cur);
  succ.push_back({});
  ht[i] = key.size();
  fresh = true;
  return key.size() - 1;
}
struct C {
  int f, m, q, r, z, b;
};
static U pack(const C &c) {
  return (U)c.f | (U)c.m << 1 | (U)c.r << 5 | (U)(c.z >= INF ? 15 : c.z) << 11 | (U)c.b << 15 | (U)c.q << 21;
}
static C unpack(U u) {
  C c;
  c.f = u & 1;
  c.m = u >> 1 & 15;
  c.r = u >> 5 & 63;
  c.z = u >> 11 & 15;
  if (c.z == 15)
    c.z = INF;
  c.b = u >> 15 & 63;
  c.q = u >> 21;
  return c;
}
// modes: 0 D; 1 N; 2 zigzag from C; 3 from E; 7 turn; 4 merge, 5 zigzag below, 6 B below (outcomes, f = 0); 8
// return (q = entry, z:b caller)
static void edge(int a, int b) {
  if (a < 0 || a == b)
    return;
  V &s = succ[a];
  if (s.size() < 24) {
    for (int x : s)
      if (x == b)
        return;
  }
  s.push_back(b);
}
static std::vector<int> outs, outidx;                  // outcome nodes
static std::vector<int> retList;                       // return nodes
static std::unordered_map<int, std::vector<int>> rets; // entry -> return nodes
static std::unordered_map<int, std::vector<char>> done;
static size_t wp = 0;
static int halted = -1;
static std::vector<std::pair<int, int>> bot;
static std::vector<char> botdone;
static void popped(int fl, int o, int z, int b);
static std::vector<int> botq;
static void add(int m, int q, int r, int z, int b, int f) {
  bool fresh;
  if (m >= 4 && m <= 6) {
    int n = intern(pack({0, m, q, r, 0, 0}), fresh);
    if (fresh) {
      if ((int)outidx.size() <= n)
        outidx.resize(n + 1, -1);
      outidx[n] = outs.size();
      outs.push_back(n);
      botdone.push_back(0);
    }
    edge(cur, n);
    if (f == 0 && !botdone[outidx[n]]) {
      botdone[outidx[n]] = 1;
      botq.push_back(n);
    }
    return;
  }
  edge(cur, intern(pack({f, m, q, r, zc(z), b}), fresh));
}
static void call(int q, int z, int b, const C &g) { // frame (z, b) goes on g
  bool fresh;
  int c0 = cur;
  if (g.z >= INF || (g.f == 0 && g.z % 4 == 3 && g.b % 2 == 1)) {
    intern(pack({0, 0, q, 0, zc(z), b}), fresh);
    return;
  }
  int e = intern(pack({1, 0, q, 0, zc(z), b}), fresh);
  int R = intern(pack({g.f, 8, e, 0, g.z, g.b}), fresh);
  edge(c0, R);
  if (fresh) {
    rets[e].push_back(R);
    auto it = done.find(e);
    if (it != done.end()) {
      std::vector<char> d = it->second;
      for (size_t i = 0; i < d.size(); i++)
        if (d[i]) {
          cur = R;
          popped(g.f, outs[i], g.z, g.b);
        }
      cur = c0;
    }
  }
}
static void land(int q, int r, int z, int k) {
  if (z == 0)
    add(4, q, ab(1 + r), 0, 0, k);
  else
    add(0, q, 0, z, ab(1 + r), k);
}
static void Bz(int q, int r, int z, int k) {
  if (z == 0) {
    add(6, q, r, 0, 0, k);
    return;
  }
  r = ab(r + 1);
  V o;
  subz(z, 1, o);
  for (int z1 : o) {
    if (z1 == 0)
      add(5, q, r, 0, 0, k);
    else {
      V o2;
      subz(z1, 1, o2);
      for (int z2 : o2)
        land(q, r, z2, k);
    }
  }
}
static void zz(int s, int q, int r, int z, int b, int k) {
  std::set<V> res;
  for (int j = 0; j < (b > CAP ? 4 * T + 12 : 1); j++) {
    int bb = b + j * M, S = s, Q = q, R = r;
    for (int i = 0; i < bb; i++) {
      if (S == 0) {
        R = ab(R + 1);
        S = 1;
      } else {
        Q = push(Q, R);
        R = 0;
        S = 0;
      }
    }
    if (!res.insert({S, Q, R}).second && j > P + 1)
      break;
  }
  for (auto &o : res) {
    int S = o[0], Q = o[1], R = o[2];
    V oz;
    subz(z, 1, oz);
    if (S == 0) {
      for (int z1 : oz)
        land(Q, R, z1, k);
    } else {
      int Q2 = push(Q, R);
      for (int z1 : oz)
        Bz(Q2, 0, z1, k);
    }
  }
}
static void onpre(int n, int x, int p) {
  C c = unpack(key[n]);
  cur = n;
  V o;
  if (c.m == 0 || c.m == 1) {
    int first = x, nx = 0;
    if (c.m == 0) {
      if (qs[p].size() > 1) {
        add(1, p, x, c.z, c.b, c.f);
        return;
      }
    } else {
      first = c.r;
      nx = x;
    }
    if (first == 1)
      add(2, p, ab(3 + nx), c.z, c.b, c.f);
    else if (first == 2)
      add(0, p, 0, c.z, ab(c.b + 4 + nx), c.f);
    else {
      sub(first, 2, o);
      for (int y : o)
        call(p, y, ab(4 + nx), c);
    }
  } else { // 7
    int r = ab(3 + x);
    if (c.r == 0) {
      if (c.b == 0) {
        subz(c.z, 1, o);
        for (int z1 : o)
          land(p, r, z1, c.f);
      } else
        add(2, p, r, c.z, c.b, c.f);
    } else {
      int e = c.r - 1;
      if (c.b == 0)
        land(p, r, c.z >= INF ? INF : zc(c.z + e), c.f);
      else if (e == 0)
        add(0, p, 0, c.z, ab(c.b + 1 + r), c.f);
      else
        call(p, ab(e), ab(1 + r), c);
    }
  }
}
static void popped(int fl, int on, int z, int b) {
  C c = unpack(key[on]);
  if (c.m == 4)
    add(0, c.q, 0, z, ab(b + c.r), fl);
  else if (c.m == 5)
    add(2, c.q, c.r, z, b, fl);
  else if (b >= 2) {
    V o;
    sub(b, 2, o);
    for (int b2 : o)
      add(7, c.q, c.r, z, b2, fl);
  } else {
    if (z == 1) {
      if (halted < 0)
        halted = cur;
      return;
    }
    V o;
    subz(z, 2, o);
    for (int z1 : o)
      Bz(c.q, ab(c.r + 3), z1, fl);
  }
}
static void phaseA(size_t mx) {
  while ((wp < key.size() || !pend.empty() || !botq.empty()) && halted < 0 && key.size() < mx) {
    if (!pend.empty()) {
      Pend x = pend.back();
      pend.pop_back();
      onpre(x.n, x.x, x.p);
      continue;
    }
    if (!botq.empty()) {
      int o = botq.back();
      botq.pop_back();
      cur = -1;
      for (auto &g : bot)
        popped(0, o, g.first, g.second);
      continue;
    }
    int n = wp++;
    C g = unpack(key[n]);
    cur = n;
    if (g.m >= 4 && g.m != 7)
      continue;
    if (g.m == 0 && qs[g.q].size() == 1)
      add(3, g.q, 2, g.z, g.b, g.f);
    else if (g.m == 2)
      zz(0, g.q, g.r, g.z, g.b, g.f);
    else if (g.m == 3)
      zz(1, g.q, g.r, g.z, g.b, g.f);
    else {
      waitq[g.q].push_back(n);
      auto pr = pre[g.q];
      for (auto &e : pr)
        onpre(n, e.first, e.second);
    }
  }
}
// ---- outcome sets by strongly connected components (iterative Tarjan); returns the number of new outcomes
// applied
typedef std::vector<U> B;
struct HB {
  size_t operator()(const B &v) const {
    size_t h = 7;
    for (U x : v)
      h = mix(h ^ x);
    return h;
  }
};
static size_t phaseB(size_t &nscc, size_t &nsets) {
  int N = key.size();
  size_t W = (outs.size() + 63) / 64;
  std::vector<int> low(N, 0), num(N, 0), comp(N, -1), st, cs, pos;
  int cnt = 0;
  std::vector<int> cset;
  std::unordered_map<B, int, HB> sid;
  std::vector<const B *> sets;
  auto mk = [&](const B &b) {
    auto r = sid.emplace(b, (int)sets.size());
    if (r.second)
      sets.push_back(&r.first->first);
    return r.first->second;
  };
  mk(B(W, 0));
  std::vector<int> mem;
  for (auto &kv : rets) {
    int root = kv.first;
    if (num[root])
      continue;
    cs.push_back(root);
    pos.push_back(0);
    num[root] = low[root] = ++cnt;
    st.push_back(root);
    while (!cs.empty()) {
      int v = cs.back();
      if (pos.back() < (int)succ[v].size()) {
        int w = succ[v][pos.back()++];
        if (!num[w]) {
          num[w] = low[w] = ++cnt;
          st.push_back(w);
          cs.push_back(w);
          pos.push_back(0);
        } else if (comp[w] < 0)
          low[v] = std::min(low[v], num[w]);
      } else {
        cs.pop_back();
        pos.pop_back();
        if (!cs.empty())
          low[cs.back()] = std::min(low[cs.back()], low[v]);
        if (low[v] == num[v]) {
          int c = cset.size();
          mem.clear();
          int w;
          do {
            w = st.back();
            st.pop_back();
            comp[w] = c;
            mem.push_back(w);
          } while (w != v);
          V ss;
          B self;
          for (int u : mem) {
            int oi = u < (int)outidx.size() ? outidx[u] : -1;
            if (oi >= 0) {
              if (self.empty())
                self.assign(W, 0);
              self[oi / 64] |= 1ULL << (oi % 64);
            }
            for (int x : succ[u])
              if (comp[x] != c)
                ss.push_back(cset[comp[x]]);
          }
          std::sort(ss.begin(), ss.end());
          ss.erase(std::unique(ss.begin(), ss.end()), ss.end());
          if (!ss.empty() && ss[0] == 0)
            ss.erase(ss.begin());
          if (self.empty() && ss.size() <= 1)
            cset.push_back(ss.empty() ? 0 : ss[0]);
          else {
            B b = self.empty() ? B(W, 0) : self;
            for (int s : ss) {
              const B &x = *sets[s];
              for (size_t i = 0; i < W; i++)
                b[i] |= x[i];
            }
            cset.push_back(mk(b));
          }
        }
      }
    }
  }
  nscc = cset.size();
  nsets = sets.size();
  size_t app = 0;
  std::vector<std::pair<int, int>> todo;
  for (auto &kv : rets) {
    const B &b = *sets[cset[comp[kv.first]]];
    auto &d = done[kv.first];
    if (d.size() < outs.size())
      d.resize(outs.size(), 0);
    for (size_t i = 0; i < W; i++)
      if (b[i])
        for (int j = 0; j < 64; j++)
          if (b[i] >> j & 1) {
            int o = i * 64 + j;
            if (!d[o]) {
              d[o] = 1;
              todo.push_back({kv.first, o});
            }
          }
  }
  for (auto &t : todo) {
    V rs = rets[t.first];
    for (int R : rs) {
      C g = unpack(key[R]);
      cur = R;
      popped(g.f, outs[t.second], g.z, g.b);
      app++;
      if (halted >= 0)
        return app;
    }
  }
  return app;
}
static std::string sh(int i) {
  char bf[200];
  C c = unpack(key[i]);
  std::string s;
  snprintf(bf, 200, "f%d m%d r%d top %d:%d ", c.f, c.m, c.r, c.z >= INF ? 0 : c.z, c.b);
  s = bf;
  if (c.m == 8) {
    C e = unpack(key[c.q]);
    snprintf(bf, 200, "<- return from %d:%d list", e.z, e.b);
    s += bf;
    c.q = e.q;
  } else
    s += "list";
  const V &q = qs[c.q];
  for (int j = (int)q.size() - 1; j >= (q[0] ? 3 : 1); j--) {
    snprintf(bf, 200, " %d", q[j]);
    s += bf;
  }
  if (q[0]) {
    snprintf(bf, 200, " ... (%d,%d)", q[1], q[2]);
    s += bf;
  }
  return s;
}
#ifndef NOMAIN
int main(int c, char **v) { // CAP T P SC F ND MAXNODES [trace]
  setvbuf(stdout, 0, _IOLBF, 0);
  CAP = atoi(v[1]);
  T = atoi(v[2]);
  P = atoi(v[3]);
  SC = atoi(v[4]);
  F = atoi(v[5]);
  ND = atoi(v[6]);
  size_t mx = atol(v[7]);
  int q0 = qget({0});
  for (int b = 1; b <= CAP + M; b++)
    bot.push_back({INF, b});
  for (int z = 1; z <= ZC + 4; z++)
    if (z % 4 == 3)
      for (int b = 1; b <= CAP + M; b += 2)
        bot.push_back({z, b});
  V cl;
  std::vector<char> seen(1 << 22, 0);
  for (int x = 2; x <= CAP + M; x += 4) {
    int w = push(q0, x);
    if (!seen[w]) {
      seen[w] = 1;
      cl.push_back(w);
    }
  }
  for (size_t h = 0; h < cl.size(); h++)
    for (int x = 1; x <= CAP + M; x += 4) {
      int w = push(cl[h], x);
      if (!seen[w]) {
        seen[w] = 1;
        cl.push_back(w);
      }
    }
  bool fr;
  for (int q : cl) {
    bool one = qs[q].back() == 1 && qs[q].size() > 1;
    for (auto &g : bot)
      if (!(g.first < INF && g.second == 1 && one))
        intern(pack({0, 0, q, 0, g.first, g.second}), fr);
    if (one)
      for (int z = 4; z <= ZC + 4; z += 4)
        intern(pack({0, 0, q, 0, z, 2}), fr);
  }
  printf("tidy lists %zu nodes %zu\n", cl.size(), key.size());
  for (int round = 1;; round++) {
    phaseA(mx);
    if (halted >= 0 || key.size() >= mx)
      break;
    size_t ns = 0, nt = 0, a = phaseB(ns, nt), e = 0;
    for (auto &s : succ)
      e += s.size();
    printf(
        "round %d: nodes %zu edges %zu lists %zu entries %zu outcomes %zu scc %zu sets %zu new %zu  %.0fs\n",
        round, key.size(), e, qs.size(), rets.size(), outs.size(), ns, nt, a, clock() / 1e6);
    if (halted >= 0)
      break;
    if (a == 0) {
      break;
    }
  }
  printf("%s nodes %zu lists %zu entries %zu outcomes %zu\n",
         halted >= 0        ? "ABSTRACT HALT"
         : key.size() >= mx ? "LIMIT"
                            : "CLOSED",
         key.size(), qs.size(), rets.size(), outs.size());
  if (halted >= 0 && c > 8) {
    V tr;
    for (int i = halted; i >= 0; i = par[i])
      tr.push_back(i);
    std::reverse(tr.begin(), tr.end());
    int n = atoi(v[8]);
    for (size_t i = tr.size() > (size_t)n ? tr.size() - n : 0; i < tr.size(); i++)
      puts(sh(tr[i]).c_str());
  }
}
#endif
