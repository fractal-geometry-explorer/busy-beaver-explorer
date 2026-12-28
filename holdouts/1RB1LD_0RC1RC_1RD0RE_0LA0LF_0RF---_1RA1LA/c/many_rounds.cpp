// The real run of 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA by whole rounds, many at once from the low digits of n (README, "Many rounds at
// once").
//
// At the start of a round the tape is  zone (110)^n 01 A>.  With n = 4 m + c a round reads one binary digit of m:  m = 2 q + b -> 3 q + a,
// where a, the next c and the change of the zone depend on b, c and the last blocks of the zone.  sim() makes one round cell by cell on a
// short body; round1() looks it up in a tree over the blocks read; jump() makes 48 * 2^t rounds on the low digits of m, as two halves.
//
// g++ -O2 -std=c++17 -o many_rounds many_rounds.cpp -lgmpxx -lgmp
// ./many_rounds T        12 jumps of each size 48 * 2^t, t < T (12: 2.4 million rounds; 18: 151 million, 45 minutes); stops at a halt
// ./many_rounds 0 R      prints n and the zone of the first R rounds, one by one
// If the directory $LR_CKPT is set, the state is kept there and a new start goes on from it.
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
typedef long long ll;
typedef __int128 i128;
static const char *M = "1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA";
struct Tr {
  int w, d, n;
};
static Tr TT[6][2];
static vector<unsigned char> T;
ll sims = 0, simst = 0;
int maxread = 0;
ll deep[8];
struct Leaf {
  int d;
  bool bot;
  vector<int> push;
  ll a;
  bool halt;
};                     // push bottom..top
static vector<int> st; // zone, bottom..top
// one round on the zone st, n = r mod 8; result for n = 8q + r: n' = 12 q + a
Leaf sim(int r) {
  int tot = 0;
  for (int x : st) tot += x + 1;
  for (int cap = 64;; cap *= 2) {
    int k = 0, len = 0;
    while (k < (int)st.size() && len < cap) {
      len += st[st.size() - 1 - k] + 1;
      k++;
    }
    bool all = k == (int)st.size();
    for (ll n0 = 32 + r + 8 * ((len + 15) / 16);; n0 *= 2) {
      if (n0 % 8 != r) n0 = n0 / 8 * 8 + r;
      size_t need = 4000 + len * 3 + n0 * 14;
      if (T.size() < need) T.resize(need);
      memset(T.data(), 0, need);
      const int lo0 = 1000;
      int p = lo0;
      vector<int> pos;
      for (int j = k; j > 0; j--) {
        pos.push_back(p);
        int x = st[st.size() - j];
        for (int i = 0; i < x; i++) T[p++] = 1;
        T[p++] = 0;
      }
      for (ll i = 0; i < n0; i++) {
        T[p++] = 1;
        T[p++] = 1;
        T[p++] = 0;
      }
      T[p++] = 0;
      T[p++] = 1;
      int hi = p, lo = p, s = 0;
      bool redo = false, big = false;
      sims++;
      for (;;) {
        const Tr &t = TT[s][T[p]];
        simst++;
        if (p < lo) {
          lo = p;
          if (lo < lo0 && !all) {
            redo = true;
            break;
          }
          if (lo < 20) {
            fprintf(stderr, "left overflow\n");
            exit(3);
          }
        }
        if (t.n < 0) {
          Leaf L;
          L.halt = true;
          L.bot = lo < lo0;
          int d = k;
          if (!L.bot) {
            d = 0;
            while (pos[k - 1 - d] > lo) d++;
            d++;
          }
          if (L.bot) d = k;
          L.d = d;
          L.a = 0;
          return L;
        }
        T[p] = t.w;
        p += t.d;
        s = t.n;
        if (p > hi) {
          hi = p;
          if ((size_t)hi + 10 > need) {
            big = true;
            break;
          }
          if (s == 0 && T[p - 1] == 1 && T[p - 2] == 0) {
            int e = p - 2, u = 0;
            while (e - 3 >= lo && !T[e - 1] && T[e - 2] && T[e - 3]) e -= 3, u++;
            if (u >= 8) {
              Leaf L;
              L.halt = false;
              L.bot = lo < lo0;
              int d = k;
              if (!L.bot) {
                d = 0;
                while (pos[k - 1 - d] > lo) d++;
                d++;
              }
              L.d = d;
              int b = L.bot ? lo : pos[k - d];
              // strip units while they stay above b
              while (e - 3 >= b && !T[e - 1] && T[e - 2] && T[e - 3]) e -= 3, u++;
              // one unit back: e is the end of the zone + first unit
              int q = 0;
              vector<int> o;
              for (int i = b; i < e; i++) {
                if (T[i])
                  q++;
                else {
                  o.push_back(q);
                  q = 0;
                }
              }
              // the rest q ones continue into the last unit counted
              o.push_back(q + 2);
              // cells: ... 1^q | 110 ... -> block q+2, body u-1
              if (L.bot) {
                size_t z = 0;
                while (z < o.size() && o[z] == 0) z++;
                o.erase(o.begin(), o.begin() + z);
              }
              L.push = o;
              ll n2 = u - 1;
              L.a = n2 - 12 * ((n0 - r) / 8);
              return L;
            }
          }
        }
      }
      if (redo) break;
      if (big) {
        fprintf(stderr, "big\n");
        exit(3);
      }
    }
    if (all) {
      fprintf(stderr, "odd\n");
      exit(3);
    }
  }
}
struct Node {
  int leaf = -1;
};
static vector<Node> nd;
static vector<Leaf> lf;
struct KH {
  size_t operator()(uint64_t x) const {
    x *= 0x9E3779B97F4A7C15ull;
    return x ^ (x >> 32);
  }
};
// children: small direct table for blocks < 16 (and bottom = index 0 shifted), others in a hash map
static const int S = 16;
static vector<array<int, S>> ch;
static unordered_map<uint64_t, int, KH> big;
int newnode() {
  nd.push_back({});
  array<int, S> a;
  a.fill(-1);
  ch.push_back(a);
  return nd.size() - 1;
}
int child(int v, int b, bool mk) {
  if (b + 1 < S) {
    int c = ch[v][b + 1];
    if (c < 0 && mk) {
      c = newnode();
      ch[v][b + 1] = c;
    }
    return c;
  }
  uint64_t k = ((uint64_t)v << 32) | (uint32_t)b;
  auto it = big.find(k);
  if (it != big.end()) return it->second;
  if (!mk) return -1;
  int c = newnode();
  big[k] = c;
  return c;
}
static int root[8];
ll rounds = 0;
int c_ = 2;
size_t maxst = 0;
bool halted = false;
static ll hist[64];
// a round with n = 4m + c, m = 2q + b : returns a' with m' = 3q + a'
static vector<pair<int, vector<int>>> words; // of the leaves, top block first
inline ll round1(int b) {
  int r = 4 * b + c_;
  int v = root[r], i = 0;
  Leaf *L;
  for (;;) {
    if (nd[v].leaf >= 0) {
      L = &lf[nd[v].leaf];
      break;
    }
    int x = i < (int)st.size() ? st[st.size() - 1 - i] : -1;
    int w = child(v, x, false);
    if (w < 0 || (x < 0 && nd[w].leaf < 0)) {
      Leaf N = sim(r);
      {
        vector<int> w;
        for (int j = 0; j < N.d; j++) w.push_back(st[st.size() - 1 - j]);
        words.push_back({r, w});
      }
      int u = root[r];
      for (int j = 0; j < N.d; j++) u = child(u, st[st.size() - 1 - j], true);
      if (N.bot) u = child(u, -1, true);
      if (nd[u].leaf >= 0) {
        fprintf(stderr, "dup\n");
        exit(3);
      }
      lf.push_back(N);
      nd[u].leaf = lf.size() - 1;
      int cells = 0;
      for (int j = 0; j < N.d; j++) cells += st[st.size() - 1 - j] + 1;
      maxread = max(maxread, cells);
      hist[min(63, cells / 20)]++;
      L = &lf.back();
      break;
    }
    v = w;
    i++;
  }
  if (L->halt) {
    halted = true;
    return 0;
  }
  st.resize(st.size() - L->d);
  st.insert(st.end(), L->push.begin(), L->push.end());
  if (st.size() > maxst) maxst = st.size();
  rounds++;
  int c2 = ((L->a % 4) + 4) % 4;
  c_ = c2;
  return (L->a - c2) / 4;
}
// checkpoint: $LR_CKPT/state
static string ckdir() {
  const char *d = getenv("LR_CKPT");
  return d ? string(d) + "/state" : "";
}
void insertLeaf(int r, const vector<int> &w, Leaf N) {
  int u = root[r];
  for (int x : w) u = child(u, x, true);
  if (N.bot) u = child(u, -1, true);
  lf.push_back(N);
  nd[u].leaf = lf.size() - 1;
}
void save(int t, int rep, const mpz_class &m) {
  string f = ckdir();
  if (f.empty()) return;
  ofstream o(f + ".tmp");
  o << "zone1 " << t << " " << rep << " " << rounds << " " << c_ << " " << sims << " " << maxread << " " << maxst << "\n"
    << m.get_str(62) << "\n"
    << st.size();
  for (int x : st) o << " " << x;
  o << "\n" << lf.size() << "\n";
  for (size_t i = 0; i < lf.size(); i++) {
    o << words[i].first << " " << words[i].second.size();
    for (int x : words[i].second) o << " " << x;
    const Leaf &L = lf[i];
    o << " " << L.d << " " << L.bot << " " << L.a << " " << L.halt << " " << L.push.size();
    for (int x : L.push) o << " " << x;
    o << "\n";
  }
  o << "end\n";
  o.close();
  rename((f + ".tmp").c_str(), f.c_str());
}
bool load(int &t, int &rep, mpz_class &m) {
  string f = ckdir();
  if (f.empty()) return false;
  ifstream i(f);
  if (!i) return false;
  string k, ms;
  i >> k;
  if (k != "zone1") return false;
  i >> t >> rep >> rounds >> c_ >> sims >> maxread >> maxst >> ms;
  m.set_str(ms, 62);
  size_t n;
  i >> n;
  st.assign(n, 0);
  for (int &x : st) i >> x;
  size_t q;
  i >> q;
  for (size_t j = 0; j < q; j++) {
    int r;
    i >> r >> n;
    vector<int> w(n);
    for (int &x : w) i >> x;
    Leaf L;
    i >> L.d >> L.bot >> L.a >> L.halt >> n;
    L.push.assign(n, 0);
    for (int &x : L.push) i >> x;
    insertLeaf(r, w, L);
    words.push_back({r, w});
  }
  i >> k;
  if (k != "end") {
    fprintf(stderr, "bad state\n");
    exit(3);
  }
  return true;
}
struct Out {
  mpz_class v;
  mpz_class M;
};
// 48*2^t rounds on the low digits
bool jump(int t, const mpz_class &v, Out &o) {
  if (t == 0) {
    i128 x = (i128)v.get_ui();
    for (int i = 0; i < 48; i++) {
      int b = (int)(x & 1);
      i128 q = (x - b) / 2;
      ll a = round1(b);
      if (halted) {
        return false;
      }
      x = 3 * q + a;
    }
    // to mpz
    bool ng = x < 0;
    unsigned __int128 y = ng ? -(unsigned __int128)x : (unsigned __int128)x;
    mpz_class z((unsigned long)(y >> 64));
    z <<= 64;
    z += (unsigned long)y;
    if (ng) z = -z;
    o.v = z;
    static mpz_class P;
    if (P == 0) mpz_ui_pow_ui(P.get_mpz_t(), 3, 48);
    o.M = P;
    return true;
  }
  size_t K = 48ull << (t - 1);
  mpz_class lo, q;
  mpz_fdiv_r_2exp(lo.get_mpz_t(), v.get_mpz_t(), K);
  mpz_fdiv_q_2exp(q.get_mpz_t(), v.get_mpz_t(), K);
  Out A;
  if (!jump(t - 1, lo, A)) return false;
  mpz_class w = A.v + A.M * q;
  mpz_fdiv_r_2exp(lo.get_mpz_t(), w.get_mpz_t(), K);
  mpz_fdiv_q_2exp(q.get_mpz_t(), w.get_mpz_t(), K);
  w = 0;
  Out B;
  if (!jump(t - 1, lo, B)) return false;
  o.v = B.v + B.M * q;
  o.M = A.M * B.M;
  return true;
}
int main(int ac, char **av) {
  for (int i = 0; i < 6; i++)
    for (int b = 0; b < 2; b++) {
      const char *s = M + 7 * i + 3 * b;
      TT[i][b] = s[2] == '-' ? Tr{1, 1, -1} : Tr{s[0] - '0', s[1] == 'R' ? 1 : -1, s[2] - 'A'};
    }
  for (int r = 0; r < 8; r++) root[r] = newnode();
  st = {3, 2, 3};
  mpz_class m = 44;
  c_ = 2;
  int kmax = atoi(av[1]);
  auto t0 = chrono::steady_clock::now();
  if (ac > 2) {
    for (int i = 0; i < atoi(av[2]); i++) {
      int b = mpz_odd_p(m.get_mpz_t());
      mpz_class q = m / 2;
      ll a = round1(b);
      m = 3 * q + (long)a;
      gmp_printf("%Zd |", mpz_class(4 * m + c_).get_mpz_t());
      for (int x : st) printf(" %d", x);
      puts("");
    }
    return 0;
  }
  int t = 0, rep = 0;
  if (load(t, rep, m))
    printf("resumed at %lld rounds\n", rounds);
  else
    for (int i = 0; i < 200; i++) {
      int b = mpz_odd_p(m.get_mpz_t());
      mpz_class q = m / 2;
      ll a = round1(b);
      m = 3 * q + (long)a;
    }
  double lastsave = 0;
  for (; t < kmax; t++, rep = 0)
    for (; rep < 12;) {
      size_t K = 48ull << t;
      mpz_class lo, q;
      mpz_fdiv_r_2exp(lo.get_mpz_t(), m.get_mpz_t(), K);
      mpz_fdiv_q_2exp(q.get_mpz_t(), m.get_mpz_t(), K);
      if (q == 0 && t > 0) {
        printf("short\n");
        return 3;
      }
      Out o;
      bool ok = jump(t, lo, o);
      double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
      if (!ok) {
        printf("*** HALT after %lld rounds, zone (bottom..top):", rounds);
        for (int x : st) printf(" %d", x);
        printf(" c=%d bits of m before this jump %zu  %.0fs\n", c_, mpz_sizeinbase(m.get_mpz_t(), 2), el);
        fflush(stdout);
        string f = ckdir();
        if (!f.empty()) {
          ofstream h(f + ".halt");
          h << rounds << " " << c_;
          for (int x : st) h << " " << x;
          h << "\n";
        }
        return 0;
      }
      m = o.v + o.M * q;
      rep++;
      if (rep % 4 == 3 || t >= 11) {
        printf("t=%d rounds %lld bits %zu nodes %zu leaves %zu sims %lld maxread %d zone %zu maxzone %zu %.0fs\n", t, rounds,
               mpz_sizeinbase(m.get_mpz_t(), 2), nd.size(), lf.size(), sims, maxread, st.size(), maxst, el);
        fflush(stdout);
      }
      if (el - lastsave > 240) {
        lastsave = el;
        if (rep == 12)
          save(t + 1, 0, m);
        else
          save(t, rep, m);
      }
    }
  save(kmax, 0, m);
  printf("reads by 20 cells:");
  for (int i = 0; i < 64; i++) printf(" %lld", hist[i]);
  puts("");
}
