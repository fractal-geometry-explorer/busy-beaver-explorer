// Learns a finite rule for the zones: a DFA that accepts zones the machine builds and rejects zones that lead to a halt, refined by sampling.
// A sampled zone that the rule accepts is rejected from then on if a halt follows within 6 rounds, or if its next zone is not accepted
// ("leaky") and the automaton of zone_stack.cpp cannot build it. If the refinement settled, the rule would be a proof. It did not settle.
//   g++ -O2 -pthread -o learn_rule learn_rule.cpp && ./learn_rule SEED BUILT HALTING ITERATIONS DIRECTION THREADS AUTOMATON_FILE HALTING_FILE
// DIRECTION: 0 reads the zone from its right end, 1 from its left end. AUTOMATON_FILE from zone_stack.cpp, HALTING_FILE: output of
// halting_zones.cpp (n mod 8, then the blocks). At most 250 cells per zone.
#define main zone_stack_main
#include "zone_stack.cpp"
#undef main
typedef vector<int> V;
struct Z {
  int c;
  S z;
  bool operator<(const Z& o) const { return c != o.c ? c < o.c : z < o.z; }
  bool operator==(const Z& o) const { return c == o.c && z == o.z; }
};
int DIR;
const int A = 20;
int cl(int x) {
  if (x <= 14) return x;
  if (x % 3 == 1) return 1;
  int r = x % 6;
  return r == 0 ? 15 : r == 2 ? 16 : r == 3 ? 17 : 18;
}
int rep(int k) { return k < 15 ? k : k == 15 ? 18 : k == 16 ? 20 : k == 17 ? 21 : 17; }
string enc(const Z& a) {
  string s;
  if (DIR == 0) {
    s += char(a.c);
    for (int i = a.z.size() - 1; i >= 0; i--) s += char(cl(a.z[i]));
  } else {
    for (auto x : a.z) s += char(cl(x));
    s += char(4 + a.c); /*c coded as symbols 4,7,10,13 at the end*/
    s.back() = char(19);
    s += char(a.c);
  }
  return s;
}
struct N {
  int c[A];
  signed char l;
  int w;
  N() {
    fill(c, c + A, -1);
    l = -1;
    w = 0;
  }
};
vector<N> t;
void add(const string& w, int l) {
  int s = 0;
  for (char h : w) {
    if (l == 1) t[s].w++;
    if (t[s].c[(int)h] < 0) {
      int k = t.size();
      t.push_back(N());
      t[s].c[(int)h] = k;
    }
    s = t[s].c[(int)h];
  }
  if (l == 1) t[s].w++;
  if (t[s].l < 0 || l == 1) t[s].l = l;
}
vector<pair<int*, int>> lg;
vector<array<int, 3>> ll;
long sc;
bool fold(int q, int b) {
  if (q == b) return true;
  if (t[b].l >= 0 && t[q].l >= 0 && t[b].l != t[q].l) return false;
  ll.push_back({q, t[q].l, t[q].w});
  if (t[b].l >= 0) {
    if (t[q].l < 0)
      t[q].l = t[b].l;
    else
      sc++;
  }
  t[q].w += t[b].w;
  for (int k = 0; k < A; k++)
    if (t[b].c[k] >= 0) {
      if (t[q].c[k] >= 0) {
        if (!fold(t[q].c[k], t[b].c[k])) return false;
      } else {
        lg.push_back({&t[q].c[k], -1});
        t[q].c[k] = t[b].c[k];
      }
    }
  return true;
}
void undo() {
  for (int i = lg.size() - 1; i >= 0; i--) *lg[i].first = lg[i].second;
  for (int i = ll.size() - 1; i >= 0; i--) t[ll[i][0]].l = ll[i][1], t[ll[i][0]].w = ll[i][2];
}
vector<int> red;
void learn(const vector<Z>& P, const vector<Z>& Q, int cap) {
  t.clear();
  t.reserve(12000000);
  t.push_back(N());
  for (auto& a : P) add(enc(a), 1);
  for (auto& a : Q) add(enc(a), 0);
  red = {0};
  vector<char> isr(t.size(), 0);
  isr[0] = 1;
  while (true) {
    int bp = -1, bk = 0, bn = -1, bw = 0;
    for (int q : red)
      for (int k = 0; k < A; k++) {
        int n = t[q].c[k];
        if (n >= 0 && !isr[n] && t[n].w > bw) bw = t[n].w, bp = q, bk = k, bn = n;
      }
    if (bn < 0) break;
    long best = -1;
    int bq = -1;
    for (int q : red) {
      lg.clear();
      ll.clear();
      sc = 0;
      t[bp].c[bk] = q;
      bool ok = fold(q, bn);
      undo();
      t[bp].c[bk] = bn;
      if (ok && sc > best) best = sc, bq = q;
    }
    if (bq < 0) {
      red.push_back(bn);
      isr[bn] = 1;
      if ((int)red.size() > cap) break;
      if (red.size() % 200 == 0) fprintf(stderr, "r%zu ", red.size());
      continue;
    }
    t[bp].c[bk] = bq;
    lg.clear();
    ll.clear();
    fold(bq, bn);
  }
  // subtrees with w=0 are dropped (reject)
}
bool acc(const Z& a) {
  int s = 0;
  for (char h : enc(a)) {
    s = t[s].c[(int)h];
    if (s < 0 || t[s].w == 0) return false;
  }
  return t[s].l == 1;
}
vector<vector<pair<int, int>>> IN;
void loadA(const char* f) {
  ifstream i(f);
  string l;
  while (getline(i, l)) {
    int p, x, q;
    if (l[0] == 'E' && sscanf(l.c_str(), "E %d %d %d", &p, &x, &q) == 3) {
      if ((int)IN.size() <= max(p, q)) IN.resize(max(p, q) + 1);
      IN[q].push_back({x, p});
    }
  }
}
bool rch(const Z& a) {
  vector<int> cur{1 + a.c};
  for (int i = a.z.size() - 1; i >= 0; i--) {
    vector<int> n;
    for (int q : cur)
      for (auto& e : IN[q])
        if (e.first == a.z[i]) n.push_back(e.second);
    sort(n.begin(), n.end());
    n.erase(unique(n.begin(), n.end()), n.end());
    cur = n;
    if (cur.empty()) return false;
  }
  return cur.size() && cur[0] == 0;
}
bool srch(const Z& x, int tr, int dp, mt19937_64& h, vector<Z>& bad) {
  for (; tr--;) {
    vector<Z> p{x};
    for (int d = 0; d < dp; d++) {
      Z a = p.back();
      R o = rnd(a.z, a.c + 4 * (h() & 1), true);
      if (o.e == 1) {
        for (auto& y : p) bad.push_back(y);
        return true;
      }
      if (o.e || cells(o.u) > 250) break;
      p.push_back({o.c, o.u});
    }
  }
  return false;
}
int main(int c, char** v) {
  for (int i = 0; i < 6; i++)
    for (int b = 0; b < 2; b++) {
      const char* s = M + 7 * i + 3 * b;
      NX[i][b] = s[2] == '-' ? -1 : s[2] - 'A';
      W[i][b] = s[0] - '0';
      DD[i][b] = s[1] == 'R' ? 1 : -1;
    }
  loadA(v[7]);
  mt19937_64 g(atoi(v[1]));
  size_t np = atoi(v[2]), nn = atoi(v[3]);
  int IT = atoi(v[4]);
  DIR = atoi(v[5]);
  int NT = atoi(v[6]);
  // positives: random runs, half of them from richer zones (restart from a random old zone with many blocks)
  vector<Z> P, T;
  set<Z> seen;
  {
    Z a{2, S(1, 3)};
    while (P.size() < np + np / 4) {
      R o = rnd(a.z, a.c + 4 * (g() & 1), true);
      if (o.e == 1) {
        printf("REACHABLE HALT %d %s\n", a.c, sh(a.z).c_str());
        return 0;
      }
      if (o.e || cells(o.u) > 250) {
        a = {2, S(1, 3)};
        continue;
      }
      a = {o.c, o.u};
      if (seen.insert(a).second) P.push_back(a);
      if (g() % 40 == 0 && P.size() > 100) {
        auto &x = P[g() % P.size()], &y = P[g() % P.size()];
        a = x.z.size() > y.z.size() ? x : y;
      }
    }
    shuffle(P.begin(), P.end(), g);
    T.assign(P.begin() + np, P.end());
    P.resize(np);
  }
  set<Z> U;
  vector<Z> Q;
  set<Z> qs;
  {
    ifstream f(v[8]);
    string l;
    while (getline(f, l)) {
      istringstream is(l);
      int r, x;
      is >> r;
      Z a{r % 4, S()};
      string tk;
      while (is >> tk)
        if (tk != "|") a.z += (unsigned char)stoi(tk);
      if (qs.insert(a).second) Q.push_back(a);
    }
    shuffle(Q.begin(), Q.end(), g);
    if (Q.size() > nn) Q.resize(nn);
  }
  printf("pos %zu test %zu neg %zu\n", P.size(), T.size(), Q.size());
  fflush(stdout);
  for (int it = 0; it < IT; it++) {
    auto t0 = time(0);
    {
      auto PP = P;
      PP.insert(PP.end(), U.begin(), U.end());
      learn(PP, Q, 3000);
    }
    int ok = 0;
    for (auto& a : T) ok += acc(a);
    // sample L by random walks weighted by positive use, flattened
    vector<Z> X;
    set<Z> xs;
    long tries = 0;
    while (X.size() < 2000 && tries++ < 2000000) {
      int s = 0;
      string w;
      while (w.size() < 90) {
        double tot = 0;
        double p[A + 1];
        double al = .5;
        for (int k = 0; k < A; k++) {
          int n = t[s].c[k];
          p[k] = n >= 0 && t[n].w > 0 ? pow(t[n].w, al) : 0;
          tot += p[k];
        }
        double fin = t[s].l == 1 ? tot * .05 + 1e-9 : 0;
        p[A] = fin;
        tot += fin;
        if (tot <= 0) break;
        double u = (g() >> 11) * 0x1p-53 * tot;
        int k = 0;
        while (k < A && (u -= p[k]) >= 0) k++;
        if (k == A) {
          Z a;
          if (DIR == 0) {
            if (w.size() < 2) break;
            a.c = w[0];
            for (size_t i = w.size() - 1; i >= 1; i--) a.z += (unsigned char)rep(w[i]);
          } else {
            a.c = w.back();
            for (size_t i = 0; i + 2 < w.size(); i++) a.z += (unsigned char)rep(w[i]);
          }
          if (cells(a.z) <= 200 && !qs.count(a) && xs.insert(a).second) X.push_back(a);
          break;
        }
        w += char(k);
        s = t[s].c[k];
      }
    }
    vector<vector<Z>> bad(NT), good(NT), soft(NT);
    atomic<int> i0{0};
    atomic<long> out{0}, hs{0}, one{0};
    auto wk = [&](int id) {
      mt19937_64 h(it * 100 + id);
      int i;
      while ((i = i0++) < (int)X.size()) {
        if (srch(X[i], 4, 6, h, bad[id])) {
          hs++;
          for (int b = 0; b < 2; b++)
            if (rnd(X[i].z, X[i].c + 4 * b, true).e == 1) one++;
          continue;
        }
        bool g1 = true;
        vector<Z> ys;
        for (int b = 0; b < 2; b++) {
          R o = rnd(X[i].z, X[i].c + 4 * b, true);
          if (o.e == 1) {
            one++;
            bad[id].push_back(X[i]);
            g1 = false;
          } else if (o.e == 0) {
            Z y{o.c, o.u};
            if (!acc(y)) {
              out++;
              ys.push_back(y);
            }
          }
        }
        if (g1 && ys.size()) {
          if (rch(X[i])) {
            for (auto& y : ys) good[id].push_back(y);
          } else
            soft[id].push_back(X[i]);
        }
      }
    };
    vector<thread> th;
    for (int i = 0; i < NT; i++) th.emplace_back(wk, i);
    for (auto& x : th) x.join();
    size_t ad = 0, ns = 0;
    for (auto& b : bad)
      for (auto& y : b)
        if (U.erase(y), qs.insert(y).second) {
          if (seen.count(y)) {
            printf("REACHABLE LEADS TO HALT %d %s\n", y.c, sh(y.z).c_str());
          }
          Q.push_back(y);
          ad++;
        }
    for (auto& b : soft)
      for (auto& y : b)
        if (!seen.count(y) && qs.insert(y).second) Q.push_back(y), ns++;
    for (auto& b : good)
      for (auto& y : b)
        if (!qs.count(y) && !seen.count(y)) U.insert(y);
    printf(
        "it %d states %zu test acc %.4f | samples %zu halt next %.5f image outside %.4f halt within 8 %.4f | neg +%zu = %zu "
        "leaky +%zu reach+ %zu %lds\n",
        it, red.size(), ok / (double)T.size(), X.size(), one / (2. * X.size()), out / (2. * X.size()), hs / (double)X.size(), ad,
        Q.size(), ns, U.size(), (long)(time(0) - t0));
    fflush(stdout);
    if (red.size() >= 3000) break;
  }
}
