// All zones the machine can reach, followed at once: a round only rewrites the right end of the zone, so the zone is a
// stack of blocks (runs of ones between single 0s) and the reachable zones form a pushdown system.
//   g++ -O2 -pthread -o zone_stack zone_stack.cpp && ./zone_stack D SECONDS [THREADS] [AUTOMATON_FILE] [W2 W0 W6]
// With W2 W0 W6 the bound D is on a weight instead: a block of two ones counts W2, a block of x ones W0 + x / W6 (at most 400 cells).
// Automaton: node 0 is the blank left end, node 1 the end of the zone, every other node is a string of top blocks still
// to be read; an edge (p, block x, q) puts x between them. A path from 0 to 1 spells a reachable zone. When a string s
// can be read from node q to node 1 and a round with n = r mod 8 stays inside s and turns it into u, the path q -u-> 1 is
// added. Remainders are free. D bounds the cells of s; "cut" counts the strings dropped for being longer.
// "HALT" would mean a reachable zone whose next round halts (if the remainder comes up). "COMPLETE": nothing left to do.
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
  const int lo = 600;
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
          while (v.size() && v.back() == 2) v.pop_back();
          for (int x : v) {
            if (x > 250) return {3, {}};
            o += (unsigned char)x;
          }
          return {0, o};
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
string sh(const S& s) {
  string o;
  for (int x : s) o += to_string(x) + " ";
  return o;
}
static int w2 = 0, w0 = 0, w6 = 0;
int size_of(const S& s) {
  if (!w2) return cells(s);
  int l = 0;
  for (int x : s) l += x == 2 ? w2 : w0 + x / w6;
  return l;
}
struct Edge {
  int p;
  int x;
};
vector<vector<Edge>> in;
vector<S> nm;
unordered_map<string, int> nid;
set<array<int, 3>> es;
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
  if (c > 7) w2 = atoi(v[5]), w0 = atoi(v[6]), w6 = atoi(v[7]);
  // node 0 = bottom (blank), node 1 = F
  nm = {S(), S()};
  in.resize(2);
  vector<vector<Item>> at(2);
  vector<set<pair<S, int>>> vis(2);
  typedef pair<int, long> PK;
  priority_queue<PK, vector<PK>, greater<PK>> pq;
  vector<Item> its;
  vector<S> why;
  unordered_map<string, array<char, 8>> memE;
  unordered_map<string, array<S, 8>> memU;
  long nh = 0, cut = 0, rules = 0, err = 0;
  function<int(const S&)> node;
  auto pushI = [&](int nd, const S& s, unsigned char need) {
    if (size_of(s) > D || (w2 && cells(s) > 400)) {
      cut++;
      return;
    }
    if (!vis[nd].insert({s, need}).second) return;
    its.push_back({nd, s, need, 0});
    pq.push({size_of(s), (long)its.size() - 1});
  };
  auto ext = [&](const Item& i, const Edge& e) {
    S s;
    s += (unsigned char)e.x;
    s += i.s;
    pushI(e.p, s, i.need);
  };
  auto addE = [&](int p, int x, int q) {
    if (!es.insert({p, x, q}).second) return;
    in[q].push_back({p, x});
    auto w = at[q];
    for (auto& i : w) ext(i, {p, x});
  };
  node = [&](const S& t) -> int {
    if (t.empty()) return 1;
    string k(t.begin(), t.end());
    auto r = nid.emplace(k, (int)nm.size());
    int id = r.first->second;
    if (r.second) {
      nm.push_back(t);
      in.push_back({});
      at.push_back({});
      vis.push_back({});
      addE(id, t[0], node(t.substr(1)));
    }
    return id;
  };
  set<int> eps;
  auto addPath = [&](int q, const S& u) {
    if (u.empty()) {
      if (q != 1 && eps.insert(q).second) pushI(q, S(), 255);
      return;
    }
    int m = node(u.substr(1));
    addE(q, u[0], m);
  };
  pushI(1, S(), 255);
  addPath(0, S(1, 3));
  map<int, long> depth;
  struct Job {
    string k;
    S s;
    bool bot;
    unsigned char need;
    array<char, 8> E;
    array<S, 8> U;
  };
  double pt = 60;
  int curc = 0;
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
      printf("  t%.0f cells %d nodes %zu items %zu sims %ld halts %ld\n", Tm(), c0, nm.size(), its.size(), (long)sims, nh);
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
      for (int r = 0; r < 8; r++)
        if (J.E[r] != 9) z->second[r] = J.E[r], U[r] = J.U[r];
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
      for (int r = 0; r < 8; r++)
        if (it.need >> r & 1) {
          if (EE[r] == 2)
            more |= 1 << r;
          else if (EE[r] == 1) {
            if (nh++ < 20) {
              printf("HALT%s node[%s] top %s r%d (%d cells)\n", bot ? " BOTTOM" : "", sh(nm[it.node]).c_str(), sh(it.s).c_str(),
                     r, cells(it.s));
              fflush(stdout);
            }
          } else if (EE[r] == 3)
            err++;
          else {
            rules++;
            depth[cells(it.s) / 10]++;
            addPath(it.node, UU[r]);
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
  if (c > 4) {
    ofstream f(v[4]);
    for (size_t q = 0; q < in.size(); q++)
      for (auto& e : in[q]) f << "E " << e.p << " " << e.x << " " << q << "\n";
    for (int q : eps) f << "X " << q << "\n";
  }
  printf(
      "D%d %s: nodes %zu edges %zu items %zu left %zu tops simulated %zu sims %ld rules %ld halts %ld cut %ld err %ld %.0fs\n "
      "rules by depth/10:",
      D, pq.empty() ? "COMPLETE" : "time", nm.size(), es.size(), its.size(), pq.size(), memE.size(), (long)sims, rules, nh, cut,
      err, Tm());
  for (auto& x : depth) printf(" %d:%ld", x.first, x.second);
  puts("");
}
