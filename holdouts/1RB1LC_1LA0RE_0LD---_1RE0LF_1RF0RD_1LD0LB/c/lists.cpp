// List-level simulator of 1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB on the tapes 0^inf D> 0 X (X = the cells to the
// right), using the rules proved in lean/Sweeps.lean; a sweep they do not cover is run cell by cell on a short piece.
// usage: [V=1] lists X SECONDS [N]      with N: one sweep at a time, printing the first N tapes (to compare with the
// machine)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
typedef long double ld;
static const char *TM = "1RB1LC1LA0RE0LD---1RE0LF1RF0RD1LD0LB";
static const string S = "01100";
struct Run {
  ll v, n;
};  // n blocks (10)^v, each followed (in L) or preceded (in R) by a separator
struct It {
  char k;
  ll v, n;
};  // R: 'B' (10)^v, 'P' (S (10)^v)^n, 'S', or a cell '0' '1'
vector<Run> L;
ll b = 0;
string w;
vector<It> R;  // the tape X: L, then (10)^b w R
ld width = 0, steps = 0;
ll fronts = 0;
map<int, ll> chains;
ll sweeps = 0;
map<string, ll> frozen, special;

static void addL(ll v) {
  if (L.size() > 1 && L.back().v == v)
    L.back().n++;
  else
    L.push_back({v, 1});
}  // L[0] stays single
static ll popL() {
  ll v = L.back().v;
  if (--L.back().n == 0) L.pop_back();
  return v;
}
static void fill(size_t k) {
  while (w.size() < k && !R.empty()) {
    It &t = R.back();
    if (t.k == 'B') {
      if (!t.v)
        R.pop_back();
      else
        w += "10", t.v--;
    } else if (t.k == 'P') {
      ll v = t.v;
      if (!--t.n) R.pop_back();
      w += S;
      R.push_back({'B', v, 0});
    } else if (t.k == 'S')
      w += S, R.pop_back();
    else
      w += t.k, R.pop_back();
  }
}
static void norm() {  // move the blocks and separators at the start of w R to b and L
  for (;;) {
    if (w.empty() && !R.empty() && R.back().k == 'B') {
      b += R.back().v;
      R.pop_back();
      continue;
    }
    fill(5);
    if (w.compare(0, 2, "10") == 0)
      w.erase(0, 2), b++;
    else if (w.compare(0, 5, S) == 0)
      w.erase(0, 5), addL(b), b = 0;
    else
      return;
  }
}
static string full() {
  string s;
  auto bl = [&](ll v) {
    while (v-- > 0) s += "10";
  };
  for (Run r : L)
    for (ll i = 0; i < r.n; i++) bl(r.v), s += S;
  bl(b);
  s += w;
  for (size_t i = R.size(); i--;) {
    It t = R[i];
    if (t.k == 'B')
      bl(t.v);
    else if (t.k == 'P')
      for (ll j = 0; j < t.n; j++) s += S, bl(t.v);
    else if (t.k == 'S')
      s += S;
    else
      s += t.k;
  }
  while (!s.empty() && s.back() == '0') s.pop_back();
  return s;
}
static string cellsweep(const string &x, bool cut, bool &h) {
  static vector<char> t;
  const int N = 6000;
  t.assign(2 * N, 0);
  int p = N, q = 3, lo = N, end = N + (int)x.size();
  for (size_t i = 0; i < x.size(); i++) t[p + 1 + i] = x[i] - '0';
  int hi = end;
  for (ll n = 0;; n++) {
    const char *a = TM + 6 * q + 3 * t[p];
    if (a[0] == '-') {
      h = true;
      return "";
    }
    t[p] = a[0] - '0';
    p += a[1] == 'R' ? 1 : -1;
    q = a[2] - 'A';
    if (cut && p >= end - 1) {
      fprintf(stderr, "past cut: %s\n", x.substr(0, 120).c_str());
      exit(2);
    }
    hi = max(hi, p);
    if (p < lo) {
      lo = p;
      if (q == 3) break;
    }
    if (p < 5 || p > 2 * N - 5) {
      fprintf(stderr, "sweep escapes\n");
      exit(2);
    }
  }
  string s;
  for (int i = p + 1; i <= hi; i++) s += char('0' + t[i]);
  if (!cut)
    while (!s.empty() && s.back() == '0') s.pop_back();
  return s;
}
static void pushback() {
  for (size_t i = w.size(); i--;) R.push_back({w[i], 0, 0});
  w.clear();
}
static void home() {  // the first block pays one, or is gone and the first separator turns into a junction
  if (L.empty()) return;
  if (L[0].v > 0) {
    L[0].v--;
    return;
  }
  fill(16);
  frozen[w.substr(0, 16)]++;
  {
    ld c = w.size();
    for (It &t : R) c += t.k == 'B' ? 2 * t.v : t.k == 'P' ? t.n * (5 + 2 * (ld)t.v) : t.k == 'S' ? 5 : 1;
    static ld was = 0;
    if (getenv("V"))
      fprintf(stderr,
              "FRONT %lld sweeps %lld width %.4Lg from right end %.0Lf moved %.0Lf last block %lld junction %s\n",
              frozen.size() ? ++fronts : 0, sweeps, width, c, c - was, b, w.substr(0, 14).c_str());
    was = c;
    // stops not yet passed again, nearest first; a stop close to one of them continues its chain
    static vector<pair<ld, int>> st;
    int chain = 1;
    while (!st.empty() && st.back().first >= c - 300) {
      ld e = st.back().first - c;
      if (e <= 300) {
        chain = max(chain, st.back().second + 1);
      }
      st.pop_back();
    }
    if (c <= 10) {
      st.clear();
      chain = 0;
    } else
      st.push_back({c, chain});
    if (chain > 1) fprintf(stderr, "CHAIN %d at front %lld width %.4Lg\n", chain, fronts, width);
    chains[chain]++;
  }
  pushback();
  if (L.size() == 1)
    R.push_back({'B', b, 0});
  else {
    R.push_back({'B', b, 0});
    R.push_back({'S', 0, 0});
    for (size_t i = L.size() - 1; i >= 2; i--) R.push_back({'P', L[i].v, L[i].n});
    // the second block has no separator before it any more
    if (L[1].n > 1) R.push_back({'P', L[1].v, L[1].n - 1});
    R.push_back({'B', L[1].v, 0});
  }
  L.clear();
  b = 2;
  w = "1";
}
int main(int c, char **v) {
  double sec = atof(v[2]);
  ll pr = c > 3 ? atoll(v[3]) : 0;
  bool one = pr > 0;
  string s = v[1];
  for (size_t i = s.size(); i--;) R.push_back({s[i], 0, 0});
  width = s.size();
  clock_t t0 = clock();
  ld next = 1e3;
  auto count = [&](ll k) {
    sweeps += k;
    steps += 2 * (ld)k * (width + k);
    width += 2 * (ld)k;
  };
  for (ll it = 1;; it++) {
    norm();
    if (one) {
      puts(full().c_str());
      if (!--pr) break;
    }
    if (!(it & 1023) && (clock() - t0) / (double)CLOCKS_PER_SEC > sec) break;
    fill(6);
    if (w.compare(0, 6, "011100") == 0) {
      special["011100 read as 101010"]++;
      w.replace(0, 6, "101010");
      norm();
    }  // D leaves the same cells of both
    fill(5);
    if (w.compare(0, 5, "01111") == 0) {
      printf("CLUSTER sweeps %lld steps about %.3Le: b=%lld junction %s\n", sweeps, steps, b,
             (fill(60), w.substr(0, 60)).c_str());
      break;
    }
    bool in = !L.empty();
    ll a = in ? L[0].v : 0, g = in ? 2 : 1;
    if (steps > next) {
      while (steps > next) next *= 10;
      fprintf(stderr, "steps about %.1Le, sweeps %lld, list %zu+%zu, %.0f s\n", steps, sweeps, L.size(), R.size(),
              (clock() - t0) / (double)CLOCKS_PER_SEC);
    }
    if (w.size() == 1 && !R.empty() && R.back().k == 'B' && R.back().v > 0 && (!in || a > 0)) {  // many plain rounds
      ll k = one ? 1 : in ? min(a, R.back().v) : R.back().v;
      b += (g + 1) * k;
      R.back().v -= k;
      if (k & 1) w[0] ^= 1;
      if (in) L[0].v -= k;
      count(k);
      if (!R.back().v) R.pop_back();
      continue;
    }
    if (in && w == "1" && R.empty() && !b && L.size() > 1 && a > 0) {  // no junction: rounds at the right end
      ll k = one ? 1 : a;
      if (L.back().v == 1)
        L.back().n += k;
      else
        L.push_back({1, k});
      L[0].v -= k;
      count(k);
      continue;
    }
    fill(12);
    bool more = !R.empty();
    if (w.compare(0, 2, "11") == 0 && (more || w.size() > 2)) {
      w.replace(0, 2, "10");
      b += g;
      home();
      count(1);
      continue;
    }
    if (w.compare(0, 3, "010") == 0 && (more || w.size() > 3)) {
      w.replace(0, 3, "101");
      b += g;
      home();
      count(1);
      continue;
    }
    if (w.compare(0, 2, "00") == 0 && b >= 2 && (more || w.size() > 3)) {
      b -= 2;
      w.replace(0, 2, S + "1");
      L.size() ? addL(b + g) : L.push_back({b + g, 1});
      b = 0;
      w.erase(0, 5);
      if (in) home();
      count(1);
      continue;
    }
    // not covered: cell by cell, with the block before the junction's block cut to 8
    fill(400);
    bool cut = !R.empty();
    if (!cut && w.size() > 900) {
      cut = true;
    }
    string y = w;
    if (y.size() > 900) {
      y = w.substr(0, 900);
    }
    special[y.substr(0, 20) + (b < 2 ? " b<2" : "")]++;
    ll n1 = L.size() == 0 ? 0 : L.size() == 1 ? 1 : 2, first = 0, extra = 0, extrab = 0;
    string x;
    if (n1 == 2) {
      x = "1010" + S;
      first = popL();
    }
    if (n1 == 1) {
      first = L[0].v;
      L.clear();
    }
    if (n1) {
      ll k = min(first, 8LL);
      extra = first - k;
      for (ll i = 0; i < k; i++) x += "10";
      x += S;
    }
    {
      ll k = min(b, 8LL);
      extrab = b - k;
      for (ll i = 0; i < k; i++) x += "10";
    }
    x += y;
    bool h = false;
    string z = cellsweep(x, cut, h);
    if (h) {
      printf("HALT sweeps %lld steps about %.3Le at w=%s b=%lld first=%lld\n", sweeps, steps, y.substr(0, 80).c_str(),
             b, first);
      break;
    }
    if (w.size() > y.size()) z += w.substr(y.size());
    if (n1 == 2) {
      if (z.compare(0, 7, "10" + S)) {
        fprintf(stderr, "odd %s\n", z.substr(0, 80).c_str());
        return 2;
      }
      z = z.substr(7);
    }
    auto lead = [](const string &q) {
      ll r = 0;
      while (q.compare(2 * r, 2, "10") == 0) r++;
      return r;
    };
    b = 0;
    if (n1) {
      ll r = lead(z);
      if (extra && r < 5) {
        fprintf(stderr, "odd first %s\n", z.substr(0, 80).c_str());
        return 2;
      }
      if (z.compare(2 * r, 5, S) == 0) {
        ll v1 = r + extra;
        if (n1 == 1)
          L.push_back({v1, 1});
        else
          addL(v1);
        z = z.substr(2 * r + 5);
        if (extrab && lead(z) < 5) {
          fprintf(stderr, "odd b\n");
          return 2;
        }
        b = extrab;
      } else {
        if (extrab) {
          fprintf(stderr, "odd c %s <- %s\n", z.substr(0, 80).c_str(), x.substr(0, 80).c_str());
          return 2;
        }
        b = extra;
      }
    } else
      b = extrab;
    w = z;
    if (n1 == 2) home();
    count(1);
  }
  fprintf(stderr, "end: steps about %.2Le, sweeps %lld, list %zu+%zu\n", steps, sweeps, L.size(), R.size());
  vector<pair<ll, string>> o;
  for (auto &k : frozen) o.push_back({-k.second, k.first});
  sort(o.begin(), o.end());
  for (auto &k : o) fprintf(stderr, "first block ran out at junction %s: %lld\n", k.second.c_str(), -k.first);
  for (auto &k : chains) fprintf(stderr, "stops in a chain of length %d: %lld\n", k.first, k.second);
  for (auto &k : special) fprintf(stderr, "cell sweep at %s: %lld\n", k.first.c_str(), k.second);
}
