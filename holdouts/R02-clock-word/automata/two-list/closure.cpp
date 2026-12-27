// Closure of the tidy states under the two-list machine: the left stack is exact (pushdown saturation), the
// right list is read by a finite automaton that knows the T last runs exactly, or the F front runs of a
// longer list.
//   g++ -O3 -o closure closure.cpp; ./closure CAP 4 T P SC 4 F ND MAX [N] < /dev/null
// CAP: runs of ones exact up to CAP, then mod 4; SC the same for the runs of the list; P, ND: count mod P and
// number of 2-mod-4 runs (up to ND) of the part of the list behind the front. Prints CLOSED, or the first
// abstract halt (with N, its last N configurations and those that made the frame under it), or LIMIT at MAX
// configurations. exact-left pushdown closure, right list read from its far end by a DFA (abstraction
// parameters below)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
typedef std::vector<int> V;
static int CAP = 16, M = 8, T = 6, P = 4, SC = 5, SM = 4, DC = 6, ND = 3, FT = 0;
static const int INF = 1000000;
static int ab(int v) {
  if (v >= INF / 2)
    return INF;
  return v <= CAP ? v : CAP + 1 + (v - CAP - 1) % M;
}
static void sub(int v, int k, V &o) {
  o.clear();
  if (v >= INF) {
    o.push_back(INF);
    return;
  }
  if (v - k >= 0)
    o.push_back(ab(v - k));
  if (v > CAP) {
    for (int j = 1; j < 3; j++) {
      int w = ab(v + j * M - k);
      if (std::find(o.begin(), o.end(), w) == o.end())
        o.push_back(w);
    }
  }
}
static int ZC = 4;
static int zc(int v) { return v >= INF / 2 ? INF : v <= ZC ? v : ZC + 1 + (v - ZC - 1) % 4; }
static void subz(int v, int k, V &o) {
  o.clear();
  if (v >= INF) {
    o.push_back(INF);
    return;
  }
  if (v - k >= 0)
    o.push_back(zc(v - k));
  if (v > ZC) {
    for (int j = 1; j < 3; j++) {
      int w = zc(v + j * 4 - k);
      if (std::find(o.begin(), o.end(), w) == o.end())
        o.push_back(w);
    }
  }
}
static int tok(int x) { return x <= SC ? x : SC + 1 + (x - SC - 1) % SM; } // size class in DFA
// DFA state: vector: [flag, tail tokens (from the end) ..., -1, count mod P, ndefects cap, since last defect
// cap]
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
static std::unordered_map<V, int, H> qid;
static std::vector<V> qs;
static std::vector<std::vector<std::pair<int, int>>> pre;
static int qget(const V &v) {
  auto it = qid.find(v);
  if (it != qid.end())
    return it->second;
  int i = qs.size();
  qid.emplace(v, i);
  qs.push_back(v);
  pre.push_back({});
  return i;
}
static std::vector<std::vector<int>> waitq; // configs waiting on preds of q
struct C {
  int m, q, r, z, b, k;
}; // modes:0 D;1 N(x=r);2 ZZ C;3 ZZ E;4 popmerge;5 popC;6 popB
struct Set {
  std::vector<unsigned long long> t;
  size_t n = 0;
  Set() : t(1 << 20, 0) {}
  static size_t h(unsigned long long k) {
    k ^= k >> 31;
    k *= 0x9E3779B97F4A7C15ULL;
    k ^= k >> 29;
    k *= 0xBF58476D1CE4E5B9ULL;
    return k ^ (k >> 32);
  }
  bool ins(unsigned long long k) {
    if (n * 10 > t.size() * 7) {
      std::vector<unsigned long long> o(t.size() * 2, 0);
      o.swap(t);
      for (auto x : o)
        if (x) {
          size_t i = h(x) & (t.size() - 1);
          while (t[i])
            i = (i + 1) & (t.size() - 1);
          t[i] = x;
        }
    }
    size_t i = h(k) & (t.size() - 1);
    while (t[i]) {
      if (t[i] == k)
        return false;
      i = (i + 1) & (t.size() - 1);
    }
    t[i] = k;
    n++;
    return true;
  }
};
static int pc(int v) { return v >= INF ? 63 : v; }
typedef unsigned long long U;
struct Store {
  std::vector<U> k;
  std::vector<unsigned> t;
  size_t cap;
  void init(size_t mx) {
    k.reserve(mx + 1000);
    cap = 1;
    while (cap < mx * 23 / 20)
      cap *= 2;
    t.assign(cap, 0);
  }
  size_t size() const { return k.size(); }
  C operator[](size_t i) const {
    U u = k[i];
    C c;
    c.m = (u >> 1) & 7;
    c.r = (u >> 4) & 63;
    int z = (u >> 10) & 63;
    c.z = z == 63 ? INF : z;
    c.b = (u >> 16) & 63;
    c.k = (int)((u >> 22) & ((1 << 21) - 1)) - 1;
    c.q = (int)(u >> 43);
    return c;
  }
  bool ins(U u) {
    size_t i = Set::h(u) & (cap - 1);
    while (t[i]) {
      if (k[t[i] - 1] == u)
        return false;
      i = (i + 1) & (cap - 1);
    }
    k.push_back(u);
    t[i] = k.size();
    return true;
  }
};
static Store cs;
static bool PAR = false;
static std::vector<int> par;
static size_t wp = 0;
static std::unordered_map<V, int, H> kid;
static std::vector<V> ks;
static std::vector<std::vector<C>> rest;
static std::vector<std::vector<int>> waitk;
static int cur = -1;
static std::unordered_map<int, int> k1;
static std::vector<int> kpar;
static int cb = -1;
static int halted = -1;
static void add(int m, int q, int r, int z, int b, int k) {
  z = zc(z);
  unsigned long long key = 1ULL | ((unsigned long long)m << 1) | ((unsigned long long)r << 4) |
                           ((unsigned long long)pc(z) << 10) | ((unsigned long long)b << 16) |
                           ((unsigned long long)(k + 1) << 22) | ((unsigned long long)q << 43);
  if (!cs.ins(key))
    return;
  if (PAR)
    par.push_back(cur);
}
static void onpre(int ci, int x, int p);
static std::set<std::pair<int, std::pair<int, int>>> es;
static std::vector<std::pair<int, std::pair<int, int>>> pend; // (config,(x,p))
static int push0(int p, int x);
static std::vector<int> pm;
static int push(int p, int x) {
  x = ab(x);
  size_t i = (size_t)p * 64 + x;
  if (i >= pm.size())
    pm.resize((i + 64) * 2, -1);
  if (pm[i] >= 0)
    return pm[i];
  int q = push0(p, x);
  i = (size_t)p * 64 + x;
  if (i >= pm.size())
    pm.resize((i + 64) * 2, -1);
  return pm[i] = q;
}
static int push0(int p, int x) {
  const V v = qs[p];
  int t = tok(x); // v[0]=0 exact list (tokens oldest..newest, size<=T); 1: longer, window of F newest, then
                  // coarse of the dropped part: parity, defect count
  V w;
  int F = DC;
  if (v[0] == 0)
    w = v;
  else
    w = v;
  bool fresh = false;
  if (v[0] == 0 && (int)v.size() - 1 < T) {
    w.push_back(t);
  } else {
    int c = 0, nd = 0;
    V win;
    if (v[0] == 0) {
      win.assign(v.begin() + 1, v.end());
    } else {
      c = v[1];
      nd = v[2];
      win.assign(v.begin() + 3, v.end());
    }
    win.push_back(t);
    while ((int)win.size() > F) {
      int y = win[0];
      win.erase(win.begin());
      if (y % 4 != 1)
        nd = std::min(nd + 1, ND);
      c = (c + 1) % P;
    }
    w.clear();
    w.push_back(1);
    w.push_back(c);
    w.push_back(nd);
    w.insert(w.end(), win.begin(), win.end());
  }
  int q = qget(w);
  if (es.insert({q, {x, p}}).second) {
    pre[q].push_back({x, p});
    if ((int)waitq.size() <= q)
      waitq.resize(q + 1);
    for (int ci : waitq[q])
      pend.push_back({ci, {x, p}});
  }
  return q;
}
static int rm4(int v) { return v <= CAP ? v % 4 : (CAP + 1 + (v - CAP - 1)) % 4; }
static int kget(int q, int z, int b) {
  z = zc(z);
  V v{q, z, b};
  auto it = kid.find(v);
  if (it != kid.end())
    return it->second;
  int i = ks.size();
  kid.emplace(v, i);
  ks.push_back(v);
  rest.push_back({});
  waitk.push_back({});
  return i;
}
static void popped(int ci, const C &g);
static std::vector<std::pair<int, C>> pendk;
static int ctx(int q, int z, int b, const C &g);
static void addrest(int k, int z, int b, int k2) {
  z = zc(z);
  {
    static Set rs;
    if (!rs.ins(1ULL | ((unsigned long long)(k + 1) << 1) | ((unsigned long long)(k2 + 1) << 25) |
                ((unsigned long long)pc(z) << 49) | ((unsigned long long)b << 56)))
      return;
  }
  C g{0, 0, 0, z, b, k2};
  rest[k].push_back(g);
  if ((int)kpar.size() <= k)
    kpar.resize(k + 1, -1);
  kpar[k] = cur;
  if (z == 1 && b == 1 && k1.find(k) == k1.end())
    k1[k] = cur;
  if (z == 1 && b == 1 && cb < 4) {
  }
  for (int ci : waitk[k])
    pendk.push_back({ci, g});
}
static int ctx(int q, int z, int b, const C &g) {
  if (g.z >= INF || (g.k == 0 && g.z % 4 == 3 && g.b % 2 == 1))
    return 0;
  int k = kget(q, z, b);
  addrest(k, g.z, g.b, g.k);
  return k;
}
static void land(int q, int r, int z, int k) {
  if (z == 0)
    add(4, q, ab(1 + r), 0, 0, k);
  else
    add(0, q, 0, z, ab(1 + r), k);
}
static void Bz(int q, int r, int z, int k) { // B with z zeros left before the frame below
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
static void zz(int s, int q, int r, int z, int b, int k) { // s=0:C 1:E, over b ones then z zeros
  std::set<V> outs;
  for (int j = 0; j < 10; j++) {
    int bb = b + j * M;
    if (j && b <= CAP)
      break;
    int S = s, Q = q, R = r;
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
    outs.insert({S, Q, R});
  }
  for (auto &o : outs) {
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
static void onpre(int ci, int x, int p) {
  C c = cs[ci];
  cur = ci;
  if (c.m == 0) {
    if (qs[p].size() == 1) { // no next
      int n = 0;
      if (x == 1)
        add(2, p, 3 + n, c.z, c.b, c.k);
      else if (x == 2)
        add(0, p, 0, c.z, ab(c.b + 4), c.k);
      else {
        V o;
        sub(x, 2, o);
        for (int y : o) {
          int k = ctx(p, y, 4, c);
          add(0, p, 0, y, 4, k);
        }
      }
    } else
      add(1, p, x, c.z, c.b, c.k);
  } else if (c.m == 1) {
    int n = x, X = c.r;
    if (X == 1)
      add(2, p, ab(3 + n), c.z, c.b, c.k);
    else if (X == 2)
      add(0, p, 0, c.z, ab(c.b + 4 + n), c.k);
    else {
      V o;
      sub(X, 2, o);
      for (int y : o) {
        int k = ctx(p, y, ab(4 + n), c);
        add(0, p, 0, y, ab(4 + n), k);
      }
    }
  } else if (c.m == 7) { // F turn: c.r = x(adj run) , frame (z,b=c after -2)
    int r = ab(3 + x), kk = 2 + c.r;
    if (c.r == 0) {
      if (c.b == 0) {
        V o;
        subz(c.z, 1, o);
        for (int z1 : o)
          land(p, r, z1, c.k);
      } else
        add(2, p, r, c.z, c.b, c.k);
    } else {
      int e = kk - 3;
      if (c.b == 0)
        land(p, r, c.z >= INF ? INF : zc(c.z + e), c.k);
      else if (e == 0)
        add(0, p, 0, c.z, ab(c.b + 1 + r), c.k);
      else {
        int k = ctx(p, ab(e), ab(1 + r), c);
        add(0, p, 0, ab(e), ab(1 + r), k);
      }
    }
  }
}
static void popped(int ci, const C &g) {
  C c = cs[ci];
  cur = ci;
  if (c.m == 4)
    add(0, c.q, 0, g.z, ab(g.b + c.r), g.k);
  else if (c.m == 5)
    add(2, c.q, c.r, g.z, g.b, g.k);
  else {
    if (g.b >= 2) {
      V o;
      sub(g.b, 2, o);
      for (int b2 : o)
        add(7, c.q, c.r, g.z, b2, g.k);
    } else {
      if (g.z == 1) {
        if (halted < 0)
          halted = ci;
        return;
      }
      int r = ab(c.r + 3);
      V o;
      subz(g.z, 2, o);
      for (int z1 : o)
        Bz(c.q, r, z1, g.k);
    }
  }
}
static std::string sh(int i) {
  char bf[300];
  C c = cs[i];
  std::string s;
  snprintf(bf, 300, "m%d r%d top %d:%d k%d(%d:%d) q=", c.m, c.r, c.z >= INF ? 0 : c.z, c.b, c.k,
           c.k >= 0 ? ks[c.k][1] : 0, c.k >= 0 ? ks[c.k][2] : 0);
  s = bf;
  for (int x : qs[c.q]) {
    snprintf(bf, 300, "%d ", x);
    s += bf;
  }
  return s;
}
int main(int c, char **v) { // args: CAP M T P SC SM DC ND maxconfigs then states from stdin: "z b z b ... |
                            // list front..end" z=0 for infinite
  int *pp[] = {&CAP, &M, &T, &P, &SC, &SM, &DC, &ND};
  for (int i = 0; i < 8; i++)
    *pp[i] = atoi(v[i + 1]);
  if (getenv("FT"))
    FT = 1;
  long mx = atol(v[9]);
  cs.init(mx);
  PAR = c > 10;
  V e{0};
  int q0 = qget(e);
  kget(-5, 0, 0); // context 0: any clean left
  std::vector<int> bz, bo, bl;
  for (int x = 1; x <= CAP + M; x++) {
    if (x % 4 == 3)
      bz.push_back(x);
    if (x % 2)
      bo.push_back(x);
  }
  if (getenv("ZC"))
    ZC = atoi(getenv("ZC"));
  for (int z : bz)
    for (int b : bo)
      addrest(0, z, b, 0);
  for (int b = 1; b <= CAP + M; b++)
    addrest(0, INF, b, -1);
  // all clean lists
  std::vector<int> cl;
  std::vector<char> sn;
  for (int x = 1; x <= CAP + M; x++)
    if (x % 4 == 2)
      cl.push_back(push(q0, x));
  std::vector<char> seen(1 << 20, 0);
  size_t h = 0;
  {
    std::vector<int> u;
    for (int x : cl)
      if (!seen[x]) {
        seen[x] = 1;
        u.push_back(x);
      }
    cl = u;
  }
  while (h < cl.size()) {
    int q = cl[h++];
    for (int x = 1; x <= CAP + M; x++)
      if (x % 4 == 1) {
        int w = push(q, x);
        if (!seen[w]) {
          seen[w] = 1;
          cl.push_back(w);
        }
      }
  }
  for (int q : cl) {
    for (int z : bz)
      for (int b : bo) {
        if (b == 1 && qs[q].back() == 1)
          continue;
        add(0, q, 0, z, b, 0);
      }
    for (int b = 1; b <= CAP + M; b++)
      add(0, q, 0, INF, b, -1);
    if (qs[q].back() == 1)
      for (int z = 2; z <= CAP + M; z++) {
        if (z % 4 == 0)
          add(0, q, 0, z, 2, 0);
      }
  }
  printf("clean lists %zu clean configs %zu\n", cl.size(), cs.size());
  while (wp < cs.size() || !pend.empty() || !pendk.empty()) {
    if (halted >= 0 || (long)cs.size() > mx)
      break;
    {
      static long it = 0, nx = 1000000;
      if ((long)cs.size() > nx) {
        nx += nx / 2;
        printf("  .. configs %zu q %zu k %zu wl %zu\n", cs.size(), qs.size(), ks.size(), cs.size() - wp);
        fflush(stdout);
      }
    }
    if (!pend.empty()) {
      auto x = pend.back();
      pend.pop_back();
      onpre(x.first, x.second.first, x.second.second);
      continue;
    }
    if (!pendk.empty()) {
      auto x = pendk.back();
      pendk.pop_back();
      popped(x.first, x.second);
      continue;
    }
    int i = wp++;
    C g = cs[i];
    cur = i;
    if (g.m == 0 && qs[g.q].size() == 1) {
      add(3, g.q, 2, g.z, g.b, g.k);
    } else if (g.m == 0 || g.m == 1 || g.m == 7) {
      if ((int)waitq.size() <= g.q)
        waitq.resize(g.q + 1);
      waitq[g.q].push_back(i);
      auto pr = pre[g.q];
      for (auto &e : pr)
        onpre(i, e.first, e.second);
    } else if (g.m == 2)
      zz(0, g.q, g.r, g.z, g.b, g.k);
    else if (g.m == 3)
      zz(1, g.q, g.r, g.z, g.b, g.k);
    else {
      if (g.k < 0) {
        puts("pop of bottom?");
        return 1;
      }
      waitk[g.k].push_back(i);
      auto rs = rest[g.k];
      for (auto &x : rs)
        popped(i, x);
    }
  }
  printf("%s configs %zu q %zu k %zu worklist %zu\n",
         halted >= 0       ? "ABSTRACT HALT"
         : wp >= cs.size() ? "CLOSED"
                           : "LIMIT",
         cs.size(), qs.size(), ks.size(), cs.size() - wp);
  if (halted >= 0 && c > 10) {
    std::vector<int> tr;
    for (int i = halted; i >= 0; i = par[i])
      tr.push_back(i);
    std::reverse(tr.begin(), tr.end());
    printf("trace %zu\n", tr.size());
    int n = atoi(v[10]);
    for (size_t i = tr.size() > (size_t)n ? tr.size() - n : 0; i < tr.size(); i++)
      puts(sh(tr[i]).c_str());
  }
  if (halted >= 0 && PAR) {
    int k = cs[halted].k;
    auto it = k1.find(k);
    if (it != k1.end()) {
      puts("--- creator of the (1,1) frame context");
      std::vector<int> tr;
      for (int i = it->second; i >= 0; i = par[i])
        tr.push_back(i);
      std::reverse(tr.begin(), tr.end());
      for (size_t i = tr.size() > 60 ? tr.size() - 60 : 0; i < tr.size(); i++)
        puts(sh(tr[i]).c_str());
    }
  }
}