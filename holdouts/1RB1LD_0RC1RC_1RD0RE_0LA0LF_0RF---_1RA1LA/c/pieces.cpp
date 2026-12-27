// Which short pieces can occur in a zone? A zone is written as tokens: a block other than 2 together with the number of 2s right of it (exact below T,
// then only its remainder mod MOD). The program collects all pieces of K tokens, first from random runs, then from the zones that rounds make
// out of zones built of collected pieces, and prints the zones of that kind that halt. If the collection settled without a halt, the machine
// would never halt. By sampling, not a proof.
//   g++ -O2 -pthread -o pieces pieces.cpp && ./pieces SEED K T MOD SECONDS THREADS MAXCELLS HALTING_FILE
// HALTING_FILE: output of halting_zones.cpp, or an empty file.
#define main zone_stack_main
#include "zone_stack.cpp"
#undef main
typedef vector<int> V;
typedef unsigned long long u64;
struct Z {
  int c;
  S z;
};
int K, T0, MD, MC;
// tokens: block x!=2 -> x (cap), run of m 2s between non-2 blocks -> 1000+m or class ; nearest first, starts with 5000+c, ends with 6000
int bx(int x) { return x <= 20 ? x : 21 + (x - 21) % 12; }
int cm(int m) { return m < T0 ? m : T0 + (m - T0) % MD; }
V tok(const Z& a) {
  V t{5000 + a.c};
  int m = 0;
  for (int i = a.z.size() - 1; i >= 0; i--) {
    if (a.z[i] == 2)
      m++;
    else {
      t.push_back(100 * cm(m) + bx(a.z[i]));
      m = 0;
    }
  }
  t.push_back(m ? 6001 + cm(m) : 6000);
  return t;
}
struct H {
  size_t operator()(const V& v) const {
    size_t h = 1469598103934665603ull;
    for (int x : v) h = (h ^ x) * 1099511628211ull;
    return h;
  }
};
unordered_map<V, vector<int>, H> nx;
size_t nf = 0;
V pre() { return V(1, -1); }
unordered_map<V, vector<V>, H> ex;
vector<pair<V, int>> fl; /*factors*/
bool addz(const Z& a, int* nw = nullptr) {
  V t = tok(a);
  bool any = false;
  V ctx;
  for (int& x : t) {
    auto& v = nx[ctx];
    if (find(v.begin(), v.end(), x) == v.end()) {
      v.push_back(x);
      nf++;
      any = true;
      fl.push_back({ctx, x});
    }
    auto& e = ex[ctx];
    if (e.size() < 6)
      e.push_back(V(t.begin(), t.begin() + (&x - &t[0])));
    else if (rand() % 64 == 0)
      e[rand() % 6] = V(t.begin(), t.begin() + (&x - &t[0]));
    ctx.push_back(x);
    if ((int)ctx.size() >= K) ctx.erase(ctx.begin());
  }
  return any;
}
bool samp(mt19937_64& g, Z& a) {
  size_t nfl = fl.size();
  size_t k = g() % 3 ? g() % nfl : nfl - 1 - g() % max<size_t>(1, min<size_t>(nfl, 2000));
  V ctx = fl[k].first;
  int x = fl[k].second;
  V w;
  {
    auto& e = ex[ctx];
    w = e[g() % e.size()];
  }
  // with chance 1/2 re-draw the beginning: walk from the start until a context met by an example is left alone
  while (true) {
    w.push_back(x);
    if (x >= 6000) break;
    if (w.size() > 120) return false;
    ctx.push_back(x);
    if ((int)ctx.size() >= K) ctx.erase(ctx.begin());
    auto it = nx.find(ctx);
    if (it == nx.end()) return false;
    x = it->second[g() % it->second.size()];
  }
  a.z.clear();
  V bl;
  int ce = 0;
  for (int x : w) {
    if (x >= 6000) {
      int m = x > 6000 ? x - 6001 : 0;
      if (m >= T0 && g() % 2) m += MD * (g() % 3);
      for (int i = 0; i < m; i++) bl.push_back(2);
      break;
    }
    if (x >= 5000) {
      a.c = x - 5000;
      continue;
    }
    int m = x / 100, b = x % 100;
    if (m >= T0 && g() % 2) m += MD * (g() % 4);
    if (b > 20 && g() % 2) b += 12;
    for (int i = 0; i < m; i++) bl.push_back(2);
    bl.push_back(b);
    ce += 3 * m + b + 1;
    if (ce > MC) return false;
  }
  for (int i = bl.size() - 1; i >= 0; i--) a.z += (unsigned char)bl[i];
  return bl.size() > 0;
}
int main(int c, char** v) {
  for (int i = 0; i < 6; i++)
    for (int b = 0; b < 2; b++) {
      const char* s = M + 7 * i + 3 * b;
      NX[i][b] = s[2] == '-' ? -1 : s[2] - 'A';
      W[i][b] = s[0] - '0';
      DD[i][b] = s[1] == 'R' ? 1 : -1;
    }
  mt19937_64 g(atoi(v[1]));
  K = atoi(v[2]);
  T0 = atoi(v[3]);
  MD = atoi(v[4]);
  double TL = atof(v[5]);
  int NT = atoi(v[6]);
  MC = atoi(v[7]);
  auto t0 = chrono::steady_clock::now();
  auto Tm = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  // seed: real random runs
  {
    vector<Z> a(NT, Z{2, S(1, 3)});
    for (auto& x : a) addz(x);
    long n = 0;
    while (Tm() < TL / 5) {
      vector<vector<Z>> o(NT);
      vector<thread> th;
      for (int i = 0; i < NT; i++)
        th.emplace_back([&, i] {
          mt19937_64 h(g() * 0 + n * 77 + i + 1000 * atoi(v[1]));
          Z& x = a[i];
          for (int k = 0; k < 3000; k++) {
            R r = rnd(x.z, x.c + 4 * (h() & 1), true);
            if (r.e == 1) {
              printf("REAL HALT\n");
              exit(1);
            }
            if (r.e || cells(r.u) > 800) {
              x = {2, S(1, 3)};
              continue;
            }
            x = {r.c, r.u};
            o[i].push_back(x);
          }
        });
      for (auto& t : th) t.join();
      for (auto& q : o)
        for (auto& x : q) addz(x);
      n += 3000;
    }
    printf("real rounds %ld factors %zu ctx %zu\n", n * NT, nf, nx.size());
    fflush(stdout);
  }
  vector<Z> N;
  {
    ifstream f(v[8]);
    string l;
    while (getline(f, l)) {
      istringstream is(l);
      int r, x;
      is >> r;
      Z a{r % 4, S()};
      while (is >> x) a.z += (unsigned char)x;
      N.push_back(a);
    }
  }
  auto cnt = [&] {
    long k = 0;
    for (auto& a : N) {
      V t = tok(a);
      V ctx;
      bool ok = true;
      for (int x : t) {
        auto it = nx.find(ctx);
        if (it == nx.end() || find(it->second.begin(), it->second.end(), x) == it->second.end()) {
          ok = false;
          break;
        }
        ctx.push_back(x);
        if ((int)ctx.size() >= K) ctx.erase(ctx.begin());
      }
      k += ok;
    }
    return k;
  };
  printf("halting zones in language: %ld of %zu\n", cnt(), N.size());
  fflush(stdout);
  long tot = 0, hl = 0;
  double nxp = TL / 5;
  long ls = 0, ln = 0;
  int shown = 0;
  while (Tm() < TL) {
    vector<vector<Z>> o(NT), hz(NT);
    vector<thread> th;
    static long rd = 0;
    rd++;
    for (int i = 0; i < NT; i++)
      th.emplace_back([&, i] {
        mt19937_64 h(rd * 100 + i + 7919 * atoi(v[1]));
        Z x;
        for (int k = 0; k < 1500; k++) {
          if (!samp(h, x)) continue;
          R r = rnd(x.z, x.c + 4 * (h() & 1), true);
          if (r.e == 1)
            hz[i].push_back(x);
          else if (r.e == 0)
            o[i].push_back({r.c, r.u});
        }
      });
    for (auto& t : th) t.join();
    for (auto& q : o)
      for (auto& x : q) {
        tot++;
        ls++;
        if (addz(x)) ln++;
      }
    for (auto& q : hz)
      for (auto& x : q) {
        hl++;
        if (shown++ < 3) {
          printf("HALT c%d %s\n", x.c,
                 [&] {
                   string s;
                   for (int y : x.z) s += to_string(y) + " ";
                   return s;
                 }()
                     .c_str());
        }
      }
    if (Tm() > nxp) {
      nxp += TL / 8;
      printf("t%.0f samples %ld halts %ld factors %zu ctx %zu new-rate %.4f\n", Tm(), tot, hl, nf, nx.size(),
             ln / (double)max(1l, ls));
      ls = ln = 0;
      fflush(stdout);
    }
  }
  printf("halting zones in language: %ld\n", cnt());
}
