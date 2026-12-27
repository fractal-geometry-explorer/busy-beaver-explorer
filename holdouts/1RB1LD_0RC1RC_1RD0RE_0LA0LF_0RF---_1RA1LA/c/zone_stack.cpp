// All zones the machine can reach, followed at once: a round only rewrites the right end of the zone, so the zone is a
// stack of blocks (runs of ones between single 0s) and the reachable zones form a pushdown system.
//   g++ -O2 -pthread -o zone_stack zone_stack.cpp && ./zone_stack D SECONDS [THREADS] [AUTOMATON_FILE or -] [RISKY_FILE]
// The body (110)^n has n = r mod 8, and a round gives n' = (3n + k)/2 with k depending on r and the zone: n' mod 4 is then fixed and
// one more bit is new in every round. So the control state is c = n mod 4 and each round tries r = c and r = c + 4.
// Automaton: node 0 is the blank left end, node 1 + c the end of the zone with n = c mod 4, every other node is (c, string of top
// blocks still to be read); an edge (p, block x, q) puts x between them. A path from 0 to 1 + c spells a reachable zone. When a string s
// can be read from node q to node 1 + c and a round with n = r mod 8 stays inside s and turns it into u, the path q -u-> 1 + c' is added.
// D bounds the cells of s; "cut" counts the strings set aside for being longer. "COMPLETE": nothing left to do.
// "HALT ... BOTTOM" is a reachable zone whose next round halts; the chain of rounds that leads to it is printed (WITNESS).
// With RISKY_FILE (lines "weight blocks...": endings that often halt behind random left parts) the strings set aside are then taken
// up again, those first whose ending leads to a risky one.
// With -DCHEAP_RUNS, D bounds a cost in place of the cells: 3 to 8 for a block, 2m for a run of m <= 4 blocks 2 and 8 + 4 log2(m/4) for a longer
// one. Strings of more than 1,100 cells are then set aside too ("too long").
// Each rule is simulated once, on a body of 16 or more units; that longer bodies act the same is checked, not proved.
#include <bits/stdc++.h>
using namespace std;
static const char* M = "1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA";
static int W[6][2], DD[6][2], NX[6][2];
static thread_local unsigned char T[1 << 16];
typedef basic_string<unsigned char> S;  // blocks, left to right
struct R {
  char e;
  S u;
  char c = 0;
};  // e: 0 done,1 halt,2 needs more,3 error
#include <thread>
#include <atomic>
atomic<long> sims{0};
// s: top blocks; bot: blank to the left
R rnd(const S& s, int r, bool bot) {
  sims++;
  int len = 0;
  for (int x : s) len += x + 1;
  int n = 16 + r + 8 * (len / 24);
  const int lo = 1300;
  static thread_local int top = 65535;
  fill(T, T + min(65535, top + 8), 0);
  int p = lo;
  for (int x : s) {
    for (int j = 0; j < x; j++) T[p++] = 1;
    T[p++] = 0;
  }
  for (int i = 0; i < n; i++) {
    T[p++] = 1;
    T[p++] = 1;
    T[p++] = 0;
  }
  T[p++] = 0;
  T[p++] = 1;
  int hi = p, st = 0;
  for (long k = 0; k < 20000000; k++) {
    int b = T[p];
    if (NX[st][b] < 0) {
      top = hi;
      return {1, {}};
    }
    T[p] = W[st][b];
    p += DD[st][b];
    st = NX[st][b];
    if (p < lo && (!bot || p < 5)) {
      top = hi;
      return {(char)(bot ? 3 : 2), {}};
    }
    if (p > hi) {
      hi = p;
      if (p > 65000) return {3, {}};
      if (st == 0 && T[p - 1] == 1 && T[p - 2] == 0) {
        int e = p - 2, u = 0, l2 = bot ? 5 : lo;
        while (e - 3 >= l2 && !T[e - 1] && T[e - 2] && T[e - 3]) e -= 3, u++;
        if (u >= 8) {
          top = hi;
          S o;
          int a = bot ? 5 : lo;
          if (bot)
            while (!T[a]) a++;
          // cells a..; body units may include part of the last block: rebuild from a to the end of the first body unit after e
          int q = 0;
          vector<int> v;
          for (int i = a; i < e + 3; i++) {
            if (T[i])
              q++;
            else {
              v.push_back(q);
              q = 0;
            }
          }
          int n2 = u - 1;
          while (v.size() && v.back() == 2) v.pop_back(), n2++;
          for (int x : v) {
            if (x > 250) return {3, {}};
            o += (unsigned char)x;
          }
          return {0, o, (char)(n2 & 3)};
        }
      }
    }
  }
  top = hi;
  return {3, {}};
}
int cells(const S& s) {
  int l = 0;
  for (int x : s) l += x + 1;
  return l;
}
#ifdef CHEAP_RUNS
const int MAX_CELLS = 1100;
int cost(const S& s) {
  int l = 0, m = 0;
  auto run = [&] {
    l += m <= 4 ? 2 * m : 8 + (int)(4 * log2(m / 4.) + .5);
    m = 0;
  };
  for (int x : s)
    if (x == 2)
      m++;
    else {
      run();
      l += 3 + (x > 5) + (x > 11) + (x > 20) + (x > 40) + (x > 80);
    }
  run();
  return l;
}
#else
const int MAX_CELLS = 450;
int cost(const S& s) { return cells(s); }
#endif
string sh(const S& s) {
  string o;
  for (int x : s) o += to_string(x) + " ";
  return o;
}
const int KC = 42;
S key(const S& s) {
  int ce = 0;
  int i = s.size();
  while (i > 0 && ce < KC) ce += s[--i] + 1;
  return ce < KC ? S() : s.substr(i);
}
map<S, double> VV;
vector<pair<S, double>> hotl;
double bon(const S& s) {
  if (VV.empty()) return 0;
  S k = key(s);
  auto z = VV.find(k);
  double v = z == VV.end() ? 1e-7 : z->second;
  for (auto& h : hotl)
    if (s.size() >= h.first.size() && s.compare(s.size() - h.first.size(), h.first.size(), h.first) == 0) v = max(v, h.second);
  return max(0., 20 * log10(v / 1e-6));
}
struct Edge {
  int p;
  int x;
};
vector<vector<Edge>> in;
vector<S> nm;
unordered_map<string, int> nid;
typedef array<int, 3> E3;
map<E3, pair<long, int>> es;
long curI = -1;
int curR = 0;
struct Pa {
  long par;
  E3 e;
};
vector<Pa> pa;
Pa nextPa{-1, {-1, -1, -1}};
map<pair<int, int>, pair<long, int>> epsBy;
struct Item {
  int node;
  S s;
  unsigned char need;
  int pr;
};
int main(int c, char** v) {
  int D = atoi(v[1]);
  double TL = atof(v[2]);
  for (int i = 0; i < 6; i++)
    for (int b = 0; b < 2; b++) {
      const char* s = M + 7 * i + 3 * b;
      NX[i][b] = s[2] == '-' ? -1 : s[2] - 'A';
      W[i][b] = s[0] - '0';
      DD[i][b] = s[1] == 'R' ? 1 : -1;
    }
  auto t0 = chrono::steady_clock::now();
  auto Tm = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  int NT = c > 3 ? atoi(v[3]) : 4;
  // node 0 = bottom (blank), node 1 = F
  nm = vector<S>(5);
  in.resize(5);
  vector<vector<Item>> at(5);
  vector<set<pair<S, int>>> vis(5);
  auto bits = [](int c) { return (unsigned char)(17 << c); };
  unordered_map<string, array<char, 8>> memC;
  typedef pair<int, long> PK;
  priority_queue<PK, vector<PK>, greater<PK>> pq;
  vector<Item> its;
  vector<S> why;
  unordered_map<string, array<char, 8>> memE;
  unordered_map<string, array<S, 8>> memU;
  long too_long = 0, nh = 0, cut = 0, rules = 0, err = 0;
  vector<long> cutl;
  function<int(const S&, int)> node;
  auto pushI = [&](int nd, const S& s, unsigned char need) {
    if (cells(s) > MAX_CELLS) {
      too_long++;
      return;
    }
    if (!vis[nd].insert({s, need}).second) return;
    its.push_back({nd, s, need, (int)its.size()});
    pa.push_back(nextPa);
    if (VV.empty() && cost(s) > D) {
      cut++;
      cutl.push_back(its.size() - 1);
      return;
    }
    pq.push({cost(s) - (int)bon(s), (long)its.size() - 1});
  };
  auto ext = [&](const Item& i, const Edge& e) {
    S s;
    s += (unsigned char)e.x;
    s += i.s;
    nextPa = {i.pr, {e.p, e.x, i.node}};
    pushI(e.p, s, i.need);
  };
  auto addE = [&](int p, int x, int q) {
    if (!es.insert({E3{p, x, q}, {curI, curR}}).second) return;
    in[q].push_back({p, x});
    auto w = at[q];
    for (auto& i : w) ext(i, {p, x});
  };
  node = [&](const S& t, int c) -> int {
    if (t.empty()) return 1 + c;
    string k(t.begin(), t.end());
    k += (char)(251 + c);
    auto r = nid.emplace(k, (int)nm.size());
    int id = r.first->second;
    if (r.second) {
      nm.push_back(t);
      in.push_back({});
      at.push_back({});
      vis.push_back({});
      {
        int m = node(t.substr(1), c);
        long sv = curI;
        curI = -1;
        addE(id, t[0], m);
        curI = sv;
      }
    }
    return id;
  };
  set<pair<int, int>> eps;
  auto addPath = [&](int q, const S& u, int c) {
    if (u.empty()) {
      if (eps.insert({q, c}).second) {
        epsBy[{q, c}] = {curI, curR};
        nextPa = {-1, {q, -1, c}};
        pushI(q, S(), bits(c));
      }
      return;
    }
    int m = node(u.substr(1), c);
    addE(q, u[0], m);
  };
  auto itE = [&](long ix, E3& root) {
    vector<E3> p;
    while (pa[ix].par >= 0) {
      p.push_back(pa[ix].e);
      ix = pa[ix].par;
    }
    root = pa[ix].e;
    return p;
  };
  auto witness = [&](long ix, int r) {
    E3 root;
    vector<E3> path = itE(ix, root);
    vector<pair<string, int>> out;
    auto wd = [&] {
      string o;
      for (auto& e : path) o += to_string(e[1]) + " ";
      return o;
    };
    out.push_back({wd(), r});
    for (long k = 0; k < 100000; k++) {
      pair<long, int> by{-1, 0};
      if (root[0] > 4 || root[0] == 0) {
        by = epsBy[{root[0], root[2]}];
      } else {
        int i = path.size() - 1;
        while (i >= 0 && es[path[i]].first < 0) i--;
        if (i < 0) break;
        by = es[path[i]];
        path.resize(i);
      }
      auto e = itE(by.first, root);
      path.insert(path.end(), e.begin(), e.end());
      out.push_back({wd(), by.second});
    }
    printf("WITNESS %zu\n", out.size());
    for (int i = out.size() - 1; i >= 0; i--) printf("W r%d %s\n", out[i].second, out[i].first.c_str());
    fflush(stdout);
  };
  for (int i = 0; i < 4; i++) {
    nextPa = {-1, {1 + i, -1, i}};
    pushI(1 + i, S(), bits(i));
  }
  addPath(0, S(1, 3), 2);
  {
    S z(1, 6);
    z += (unsigned char)3;
    addPath(0, z, 2);
  }
  map<int, long> depth;
  struct Job {
    string k;
    S s;
    bool bot;
    unsigned char need;
    array<char, 8> E;
    array<S, 8> U;
    array<char, 8> C;
  };
  double pt = 60;
  int curc = 0;
stage2:
  while (pq.size() && Tm() < TL) {
    vector<long> bt;
    int c0 = pq.top().first;
    curc = c0;
    while (pq.size() && bt.size() < 20000 && pq.top().first <= c0 + 1) {
      bt.push_back(pq.top().second);
      pq.pop();
    }
    if (Tm() > pt) {
      pt += 60;
      printf("  t%.0f pri %d nodes %zu items %zu sims %ld halts %ld\n", Tm(), c0, nm.size(), its.size(), (long)sims, nh);
      fflush(stdout);
    }
    vector<Job> jb;
    unordered_map<string, int> ji;
    for (long ix : bt) {
      Item& it = its[ix];
      bool bot = it.node == 0;
      string k(it.s.begin(), it.s.end());
      if (bot) k += '\xff';
      auto z = memE.find(k);
      unsigned char nd = 0;
      for (int r = 0; r < 8; r++)
        if (it.need >> r & 1 && (z == memE.end() || z->second[r] == 9)) nd |= 1 << r;
      if (!nd) continue;
      auto q = ji.emplace(k, (int)jb.size());
      if (q.second) {
        Job j;
        j.k = k;
        j.s = it.s;
        j.bot = bot;
        j.need = nd;
        jb.push_back(j);
      } else
        jb[q.first->second].need |= nd;
    }
    {
      atomic<int> nx{0};
      auto wk = [&] {
        int i;
        while ((i = nx.fetch_add(8)) < (int)jb.size())
          for (int j = i; j < min<int>(i + 8, jb.size()); j++) {
            auto& J = jb[j];
            J.E.fill(9);
            for (int r = 0; r < 8; r++)
              if (J.need >> r & 1) {
                if (J.s.empty() && !J.bot)
                  J.E[r] = 2;
                else {
                  R o = rnd(J.s, r, J.bot);
                  J.E[r] = o.e;
                  J.U[r] = o.u;
                  J.C[r] = o.c;
                }
              }
          }
      };
      vector<thread> th;
      for (int i = 0; i < NT; i++) th.emplace_back(wk);
      for (auto& t : th) t.join();
    }
    for (auto& J : jb) {
      auto z = memE.find(J.k);
      if (z == memE.end()) {
        array<char, 8> E;
        E.fill(9);
        z = memE.emplace(J.k, E).first;
        memU[J.k];
      }
      auto& U = memU[J.k];
      auto& CC = memC[J.k];
      for (int r = 0; r < 8; r++)
        if (J.E[r] != 9) z->second[r] = J.E[r], U[r] = J.U[r], CC[r] = J.C[r];
    }
    for (long ix : bt) {
      Item it = its[ix];
      bool bot = it.node == 0;
      string k(it.s.begin(), it.s.end());
      if (bot) k += '\xff';
      auto& E = memE[k];
      auto& U = memU[k];
      unsigned char more = 0;
      auto EE = E;
      auto UU = U;
      auto CC = memC[k];
      for (int r = 0; r < 8; r++)
        if (it.need >> r & 1) {
          if (EE[r] == 2)
            more |= 1 << r;
          else if (EE[r] == 1) {
            if (nh++ < 8) {
              printf("HALT%s node[%s] top %s r%d (%d cells)\n", bot ? " BOTTOM" : "", sh(nm[it.node]).c_str(), sh(it.s).c_str(),
                     r, cells(it.s));
              fflush(stdout);
              if (bot) witness(ix, r);
            }
          } else if (EE[r] == 3)
            err++;
          else {
            rules++;
            depth[cells(it.s) / 10]++;
            curI = ix;
            curR = r;
            addPath(it.node, UU[r], CC[r]);
            curI = -1;
          }
        }
      if (more && !bot) {
        Item j = it;
        j.need = more;
        at[it.node].push_back(j);
        auto w = in[it.node];
        for (auto& e : w) ext(j, e);
      }
    }
  }
  if (c > 5 && VV.empty() && Tm() < TL) {
    printf("stage 1 done %.0fs nodes %zu sims %ld cut %zu\n", Tm(), nm.size(), (long)sims, cutl.size());
    ifstream f(v[5]);
    string l;
    while (getline(f, l)) {
      istringstream is(l);
      double v;
      int x;
      is >> v;
      S t;
      while (is >> x) t += (unsigned char)x;
      hotl.push_back({t, v});
    }
    map<S, map<S, int>> G;
    map<S, int> Gn;
    for (auto& z : memE) {
      S k(z.first.begin(), z.first.end());
      if (k.size() && k.back() == 255) k.pop_back();
      S a = key(k);
      if (a.empty()) continue;
      for (int r = 0; r < 8; r++)
        if (z.second[r] == 0) {
          Gn[a]++;
          S b = key(memU[z.first][r]);
          if (b.size()) G[a][b]++;
        }
    }
    map<S, double> R;
    for (auto& g : Gn) {
      double v = 1e-7;
      for (auto& h : hotl) {
        const S &k = g.first, &t = h.first;
        size_t m = min(k.size(), t.size());
        if (k.compare(k.size() - m, m, t, t.size() - m, m) == 0) v = max(v, t.size() > k.size() ? h.second * .3 : h.second);
      }
      R[g.first] = v;
    }
    VV = R;
    for (int it = 0; it < 8; it++) {
      auto N = R;
      for (auto& g : G) {
        double e = 0;
        for (auto& y : g.second) {
          auto z = VV.find(y.first);
          if (z != VV.end()) e += y.second * z->second;
        }
        N[g.first] += .5 * e / Gn[g.first];
      }
      VV = N;
    }
    int c4 = 0, c3 = 0, c5 = 0;
    for (auto& z : VV) c3 += z.second > 1e-3, c4 += z.second > 1e-4, c5 += z.second > 1e-5;
    printf("keys %zu, value >1e-3 %d >1e-4 %d >1e-5 %d\n", VV.size(), c3, c4, c5);
    fflush(stdout);
    for (long ix : cutl) pq.push({cells(its[ix].s) - (int)bon(its[ix].s), ix});
    goto stage2;
  }
  if (c > 4 && string(v[4]) != "-") {
    ofstream f(v[4]);
    for (size_t q = 0; q < in.size(); q++)
      for (auto& e : in[q]) f << "E " << e.p << " " << e.x << " " << q << "\n";
    for (auto& q : eps) f << "X " << q.first << " " << q.second << "\n";
  }
  printf(
      "D%d %s: nodes %zu edges %zu items %zu left %zu tops simulated %zu sims %ld rules %ld halts %ld cut %ld err %ld %.0fs\n "
      "rules by depth/10:",
      D, pq.empty() ? "COMPLETE" : "time", nm.size(), es.size(), its.size(), pq.size(), memE.size(), (long)sims, rules, nh, cut,
      err, Tm());
  for (auto& x : depth) printf(" %d:%ld", x.first, x.second);
  printf(" | too long: %ld\n", too_long);
}
