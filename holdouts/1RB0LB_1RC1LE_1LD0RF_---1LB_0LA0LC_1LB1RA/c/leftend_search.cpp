// 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA: search for a tape that makes the machine halt behind a real left end.
// Takes the first D cells W at the left end of the real run (head on the first cell, state B) and looks for X such that
// W X (blank elsewhere) halts. Cells of X are chosen at random when the head first reads them; a population of partial
// tapes is kept, ranked by a Monte Carlo estimate (value, and 10 trials on the tape itself) of the chance of a halt.
// A hit is replayed from W X alone before it is printed. The hit for D = 56 is proved in lean/LeftEnd.lean.
//   g++ -O2 -std=c++17 leftend_search.cpp -o leftend_search && ./leftend_search 56 60 1     (D, seconds, seed)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <ctime>
using namespace std;
typedef string S;
int wr[12] = {1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1}, mv[12] = {1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1},
    nx[12] = {1, 1, 2, 4, 3, 5, -1, 1, 0, 2, 1, 0};
static unsigned char z[1 << 18];
static char t[1 << 16];
const int O = 1 << 15;
mt19937_64 r;
struct St {
  S t, w0, X;
  double v;
};
// run one episode from tape known t; lazily random. returns 1 halt,3 episode,0 fail
int epi(const S& k0, S& out, S& X) {
  int len = k0.size();
  memset(t + O - 600, 0, 600);
  memcpy(t + O, k0.data(), len);
  int e = O + len, h = O, lo = O, s = 1;
  long lk = 0;
  int p = (r() % 5) + 2;
  for (long k = 1; k < 40000; k++) {
    if (h == e) {
      if (e - O > 1500) return 0;
      int b = (int)(r() % 8) < p;
      if (!b && !t[e - 1] && !t[e - 2]) b = 1;
      t[e++] = b;
      X += char('0' + b);
    }
    int i = s * 2 + t[h];
    if (nx[i] < 0) return h == lo ? 1 : 0;
    t[h] = wr[i];
    h += mv[i];
    s = nx[i];
    if (h < lo) {
      if (lo < O - 500) return 0;
      lo = h;
      t[h] = 0;
      if (s == 1 && k - lk == 3) {
        out = S(t + lo, e - lo);
        return 3;
      }
      lk = k;
    }
  }
  return 0;
}
unordered_map<S, double> cache;
double value(const S& w) {
  S k = w.substr(0, 48);
  auto it = cache.find(k);
  if (it != cache.end()) return it->second;
  double v = 0;
  const int n = 60;
  for (int a = 0; a < n; a++) {
    S c = k;
    for (int g = 0; g < 4; g++) {
      S o, X;
      int q = epi(c, o, X);
      if (q == 1) {
        v += 1.0 / (1 + g);
        break;
      }
      if (q != 3) break;
      c = o.substr(0, 48);
    }
  }
  v /= n;
  return cache[k] = v;
}
int main(int c, char** v) {
  int D = atoi(v[1]);
  double TL = atof(v[2]);
  r.seed(atoi(v[3]));
  vector<S> canon;
  {
    int h = 1 << 17, s = 0, lo = h;
    long lk = 0, ne = 0;
    unordered_set<S> sn;
    for (long k = 0; k < 6000000; k++) {
      int i = s * 2 + z[h];
      z[h] = wr[i];
      h += mv[i];
      s = nx[i];
      if (h < lo) {
        lo = h;
        if (s == 1 && k - lk == 3 && ++ne > 400) {
          S y((char*)z + lo, D);
          if (sn.insert(y).second) canon.push_back(y);
        }
        lk = k;
      }
    }
  }
  vector<St> pop;
  clock_t c0 = clock();
  const int B = 300;
  double best = 0;
  for (int gen = 0; double(clock() - c0) / CLOCKS_PER_SEC < TL; gen++) {
    for (auto& y : canon)
      for (int q = 0; q < (int)(100 / canon.size()) + 1; q++) pop.push_back({y, y, "", 0});
    vector<St> nw;
    unordered_set<S> seen;
    for (auto& p : pop)
      for (int a = 0; a < 4; a++) {
        S o, X = p.X;
        int q = epi(p.t, o, X);
        if (q == 1) {
          memset(z, 0, sizeof z);
          int H = 1 << 17;
          for (int j = 0; j < D; j++) z[H + j] = p.w0[j];
          for (size_t j = 0; j < X.size(); j++) z[H + D + j] = X[j] - '0';
          int h = H, s = 1, lo = h;
          long k = 0;
          for (; k < 20000000; k++) {
            int i = s * 2 + z[h];
            if (nx[i] < 0) break;
            z[h] = wr[i];
            h += mv[i];
            s = nx[i];
            if (h < lo) lo = h;
          }
          printf("HALT D=%d gen %d steps %ld frontier moved %d at frontier %d |X|=%zu\n W=", D, gen, k, H - lo, h == lo,
                 X.size());
          for (char ch : p.w0) putchar('0' + ch);
          printf("\n X=%s\n", X.c_str());
          return 0;
        }
        if (q == 3 && seen.insert(o).second) {
          double v = value(o);
          if (v > 0.02) {
            double v2 = 0;
            for (int b = 0; b < 10; b++) {
              S cc = o;
              for (int g = 0; g < 4; g++) {
                S oo, XX;
                int qq = epi(cc, oo, XX);
                if (qq == 1) {
                  v2 += 1.0 / (1 + g);
                  break;
                }
                if (qq != 3) break;
                cc = oo;
              }
            }
            v = 0.3 * v + v2 / 10;
          }
          nw.push_back({o, p.w0, X, v});
        }
      }
    sort(nw.begin(), nw.end(), [](const St& a, const St& b) { return a.v > b.v; });
    if ((int)nw.size() > B) {
      for (int j = B / 2; j < B; j++) swap(nw[j], nw[j + r() % (nw.size() - j)]);
      nw.resize(B);
    }
    pop = nw;
    if (pop.size() && pop[0].v > best) {
      best = pop[0].v;
    }
  }
  printf("D=%d nothing, best value %.3f cache %zu\n", D, best, cache.size());
}
