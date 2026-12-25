// List-level simulator of 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE--- on its E-records X 1 E>0 (X = the cells left of the
// final 1), using the turns proved in lean/Events.lean and lean/Sweeps.lean; other sweeps run cell by cell on a piece.
// Everything is kept mirrored: words are read from the head leftwards.
// usage: [V=1] lists X SECONDS [N]      with N: one sweep at a time, printing the first N tapes; V=1 prints every
// run-out build: clang++ -std=gnu++17 -O1 -DBITS=1024 -o lists lists.cpp    (_BitInt; more BITS go further and compile
// longer) Runs of equal blocks are kept as one entry, and a run is crossed at once when the state repeats after one
// block of it.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <string>
#include <vector>
using namespace std;
#ifndef BITS
#define BITS 4096
#endif
typedef _BitInt(BITS) ll;
typedef long double ld;
#include <cmath>
static int bits(ll x) {
  int lo = 0, hi = BITS - 1;
  while (lo < hi) {
    int m = (lo + hi) / 2;
    if (x >> m)
      lo = m + 1;
    else
      hi = m;
  }
  return lo;
}
static double lg(ll x) {
  if (x < 0) x = -x;
  int t = bits(x), sh = t > 60 ? t - 60 : 0;
  return t ? log10((double)(long long)(x >> sh)) + sh * log10(2.0) : 0;
}
static string num(ll x) {
  char b[64];
  if (x < ((ll)1 << 60) && x > -((ll)1 << 60))
    snprintf(b, 64, "%lld", (long long)x);
  else
    snprintf(b, 64, "%s10^%.3f", x < 0 ? "-" : "", lg(x));
  return b;
}
static const char *TM = "1RB0LE1RC0LB1RD1RF1RE0RB1LA0RD0RE---";
static const string S = "00110";
struct Run {
  ll v, n;
};
struct It {
  char k;
  ll v, n;
};  // 'B' (01)^v, 'P' (S (01)^v)^n, 'S', or a cell
vector<Run> L;
ll b = 0;
string w;
vector<It> R;  // L[0] = last block z, ..., b = first zone block, w R = defect and the rest
ll width = 0, sweeps = 0;
long fronts = 0;
map<string, ll> special, used;
static string rev(string s) {
  reverse(s.begin(), s.end());
  return s;
}
static string bl(int n) {
  string s;
  while (n-- > 0) s += "10";
  return s;
}
struct Turn {
  string pat, res;
  int gain;
};
static const string T0 = "01100";
static const Turn turns[] = {{T0 + "10" + "1100", T0 + "0" + bl(3) + T0, 0},
                             {T0 + "1100", "00" + bl(4) + T0, 0},
                             {bl(2) + "1100", bl(1) + "0" + bl(3) + T0, 0},
                             {"0111", "0110", 3},
                             {T0 + "100", "01", 6},
                             {T0 + "00", "01" + bl(3) + T0, 0},
                             {T0 + "0", "0111010" + T0, 0},
                             {bl(2) + "0", "1", 5},
                             {"0100", "", 5},
                             {"1000", "11010" + T0, 0},
                             {"011", "0", 4},
                             {"1", "0", 3}};
static void addL(ll v) {
  if (L.size() > 1 && L.back().v == v)
    L.back().n++;
  else
    L.push_back({v, 1});
}
static void fill(size_t k) {
  while (w.size() < k && !R.empty()) {
    It &t = R.back();
    if (t.k == 'B') {
      if (!t.v)
        R.pop_back();
      else
        w += "01", t.v--;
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
static string peek(size_t k) {  // the first cells of w R, nothing changed
  string s = w;
  for (size_t i = R.size(); i-- && s.size() < k;) {
    It &t = R[i];
    if (t.k == 'B')
      for (ll j = 0; j < t.v && s.size() < k; j++) s += "01";
    else if (t.k == 'P')
      for (ll j = 0; j < t.n && s.size() < k; j++) {
        s += S;
        for (ll q = 0; q < t.v && s.size() < k; q++) s += "01";
      }
    else if (t.k == 'S')
      s += S;
    else
      s += t.k;
  }
  return s;
}
static void norm() {
  for (;;) {
    if (w.empty() && !R.empty() && R.back().k == 'B') {
      b += R.back().v;
      R.pop_back();
      continue;
    }
    while (!R.empty() && ((R.back().k == 'B' && !R.back().v) || (R.back().k == 'P' && !R.back().n))) R.pop_back();
    if (w.empty() && !R.empty() && R.back().k == 'P' && R.back().n > 1) {  // a run of blocks with no defect
      It t = R.back();
      R.pop_back();
      addL(b);
      addL(t.v);
      L.back().n += t.n - 2;
      b = t.v;
      continue;
    }
    string p = peek(5);
    if (p.compare(0, 2, "01") == 0)
      fill(2), w.erase(0, 2), b++;
    else if (p.compare(0, 5, S) == 0)
      fill(5), w.erase(0, 5), addL(b), b = 0;
    else
      return;
  }
}
static string full() {
  string s;
  auto B = [&](ll v) {
    while (v-- > 0) s += "01";
  };
  for (Run r : L)
    for (ll i = 0; i < r.n; i++) B(r.v), s += S;
  B(b);
  s += w;
  for (size_t i = R.size(); i--;) {
    It t = R[i];
    if (t.k == 'B')
      B(t.v);
    else if (t.k == 'P')
      for (ll j = 0; j < t.n; j++) s += S, B(t.v);
    else if (t.k == 'S')
      s += S;
    else
      s += t.k;
  }
  while (!s.empty() && s.back() == '0') s.pop_back();
  return rev(s);
}
// one sweep from E-record x 1 E>0, plain cells
static string cellsweep(const string &x, bool cut, bool &h) {
  static vector<char> t;
  const int N = 6000;
  t.assign(2 * N, 0);
  int p = N, q = 4, lo = N - 1 - (int)x.size(), start = lo, hi = N;
  t[N - 1] = 1;
  for (size_t i = 0; i < x.size(); i++) t[lo + i] = x[i] - '0';
  for (;;) {
    const char *a = TM + 6 * q + 3 * t[p];
    if (a[0] == '-') {
      h = true;
      return "";
    }
    t[p] = a[0] - '0';
    p += a[1] == 'R' ? 1 : -1;
    q = a[2] - 'A';
    if (cut && p <= start + 1) {
      fflush(stdout);
      fprintf(stderr, "past cut: ...%s\n", x.substr(x.size() > 200 ? x.size() - 200 : 0).c_str());
      exit(2);
    }
    lo = min(lo, p);
    if (p > hi) {
      hi = p;
      if (q == 4 && t[p - 1]) break;
    }
    if (p < 5 || p > 2 * N - 5) {
      fprintf(stderr, "sweep escapes\n");
      exit(2);
    }
  }
  string s;
  for (int i = lo; i < p - 1; i++) s += char('0' + t[i]);
  return s;
}
// Crossing a run of equal blocks: when the state repeats after one block of the run, the rest is done at once.
ll jumps = 0;
struct Mark {
  bool ok = false;
  string w;
  ll b, v, n, z, sw;
  size_t nl;
  Run back;
} mark;
static map<int, long> near_;
static map<string, long> kinds;
static bool verbose = getenv("V");
static string num9(ll x) { return x < (ll)1000000 ? to_string((long long)x) : string("!") + string(60, 'x'); }
static void unread() {  // push b and the zone (without L[0]) back
  for (size_t i = w.size(); i--;) R.push_back({w[i], 0, 0});
  w.clear();
  R.push_back({'B', b, 0});
}
static void home() {  // the last block z pays 2
  if (L.empty()) return;
  ll &z = L[0].v;
  if (z >= 2) {
    z -= 2;
    return;
  }
  ll z0 = z;
  if (z0 == 1 && L.size() == 1) {
    b += 2;
    L.clear();
    return;
  }
  if (z0 == 1) {
    ll v = L[1].v + 2;
    if (--L[1].n == 0) {
      L.erase(L.begin());
      L[0].v = v;
      L[0].n = 1;
    } else
      L[0].v = v;
    return;
  }
  fill(16);
  {
    ll c = w.size();
    for (It &t : R) c += t.k == 'B' ? 2 * t.v : t.k == 'P' ? t.n * (5 + 2 * t.v) : t.k == 'S' ? 5 : 1;
    static ll was = 0;
    ll m = c - was;
    was = c;
    if (m < 0) m = -m;
    fronts++;
    kinds[rev(w.substr(0, 14))]++;
    // stops not yet passed again, nearest first; a stop close to one of them continues its chain
    static vector<pair<ll, int>> st;
    int chain = 1;
    while (!st.empty() && st.back().first >= c - 300) {
      ll e = st.back().first - c;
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
    near_[chain]++;
    if (chain > 2) fprintf(stderr, "CHAIN %d at front %ld width %s\n", chain, fronts, num(width).c_str());
    if (verbose)
      fprintf(stderr, "FRONT %ld sweeps %s from left end %s moved %s block %s defect ..%s %s\n", fronts,
              num(sweeps).c_str(), num(c).c_str(), num(m).c_str(), num(b).c_str(), rev(w.substr(0, 14)).c_str(),
              ("chain " + to_string(chain)).c_str());
  }
  unread();
  if (L.size() > 1) {
    R.push_back({'S', 0, 0});
    for (size_t i = L.size() - 1; i >= 2; i--) R.push_back({'P', L[i].v, L[i].n});
    if (L[1].n > 1) R.push_back({'P', L[1].v, L[1].n - 1});
    R.push_back({'B', L[1].v, 0});
  }
  L.clear();
  b = 0;
  w = "110";
}
int main(int c, char **v) {
  double sec = atof(v[2]);
  ll pr = c > 3 ? atoll(v[3]) : 0;
  bool one = pr > 0;
  string s = rev(v[1]);
  for (size_t i = s.size(); i--;) R.push_back({s[i], 0, 0});
  vector<Turn> T;
  for (auto t : turns) T.push_back({rev(t.pat), rev(t.res), t.gain});
  width = s.size();
  clock_t t0 = clock();
  double next = 1;
  auto count = [&](ll k) {
    sweeps += k;
    width += 2 * k;
  };
  for (ll it = 1;; it++) {
    norm();
    if (one) {
      puts(full().c_str());
      if (!--pr) break;
    }
    if (!(it & 1023) && (clock() - t0) / (double)CLOCKS_PER_SEC > sec) break;
    if (!(it & 63)) {
      double q = lg(width);
      if (q > next) {
        while (q > next) next *= 1.3;
        fprintf(stderr, "width 10^%.1f (steps about 10^%.1f), fronts %ld, list %zu+%zu, %.0f s\n", q, 2 * q, fronts,
                L.size(), R.size(), (clock() - t0) / (double)CLOCKS_PER_SEC);
      }
      if (q > BITS * 0.301 - 65) break;
    }
    if (!one && !R.empty() && L.size() > 1) {
      string key = w + "|";
      size_t i = R.size();
      while (i-- && R[i].k != 'P' && key.size() < 60) key += R[i].k, key += num9(R[i].v) + ",";
      if (i < R.size() && R[i].k == 'P' && key.size() < 60) {
        It &t = R[i];
        Run k0 = L.back();
        key += "P" + num9(t.v);
        if (mark.ok && mark.w == key && mark.b == b && mark.n == t.n + 1 && mark.nl == L.size() &&
            mark.back.v == k0.v && mark.back.n + 1 == k0.n && mark.z > L[0].v) {
          ll dz = mark.z - L[0].v, ds = sweeps - mark.sw, k = min(t.n - 1, L[0].v / dz - 2);
          if (k > 0) {
            t.n -= k;
            L.back().n += k;
            L[0].v -= k * dz;
            count(k * ds);
            jumps++;
            mark.ok = false;
          }
        }
        if (!(mark.ok && mark.w != key && mark.n == t.n &&
              mark.nl == L.size()))  // else inside one block: keep the mark
          mark = {true, key, b, t.v, t.n, L[0].v, sweeps, L.size(), L.back()};
      }
    }
    if (peek(6) == "001110") {
      fill(6);
      w.replace(0, 6, "010101");
      special["011100 read as 101010"]++;
      norm();
    }  // the signal leaves the same cells of both
    string p24 = peek(24);
    if (p24.compare(0, 6, "001111") == 0) {
      printf("CLUSTER width %s sweeps %s fronts %ld b=%s defect ..%s\n", num(width).c_str(), num(sweeps).c_str(),
             fronts, num(b).c_str(), rev(p24).c_str());
      break;
    }
    bool in = !L.empty();
    if (!one && p24.compare(0, 5, "10101") == 0 &&
        (!in || L[0].v >= 4)) {  // defect 1 after a block: pairs of plain sweeps
      // put the block back whole
      fill(5);
      ll x = 0;
      while (w.compare(1 + 2 * x, 2, "01") == 0) x++;
      if (w.size() == 1 + 2 * (size_t)x && !R.empty() && R.back().k == 'B') x += R.back().v, R.pop_back();
      string rest = w.size() > 1 + 2 * (size_t)x ? w.substr(1 + 2 * x) : "";
      ll k = x / 2;
      if (in) k = min(k, L[0].v / 4);
      b += (in ? 8 : 4) * k;
      if (in) L[0].v -= 4 * k;
      x -= 2 * k;
      count(2 * k);
      for (size_t i = rest.size(); i--;) R.push_back({rest[i], 0, 0});
      R.push_back({'B', x, 0});
      w = "1";
      continue;
    }
    bool blank = R.empty() && p24.find('1') == string::npos;
    if (blank && (in || b >= 2)) {  // no defect: <2> S in front
      ll k = 1;
      if (!one && in && L[0].v >= 2) k = L[0].v / 2;
      {
        ll y = b + (in ? 0 : -2);
        w.clear();
        addL(y);
        // later sweeps cross the new blocks
        b = 2;
        if (k > 1) {
          if (L.back().v == 2 && L.size() > 1)
            L.back().n += k - 1;
          else
            L.push_back({2, k - 1});
        }
        if (in) {
          if (k > 1) L[0].v -= 2 * (k - 1);
          home();
        }
        count(k);
        used["edge"] += k;
        continue;
      }
    }
    bool done = false;
    string pad = p24 + string(12, '0');
    if (in || b >= 2)
      for (auto &t : T)
        if (pad.compare(0, t.pat.size(), t.pat) == 0) {
          fill(t.pat.size());
          if (w.size() < t.pat.size()) w += string(12, '0');
          w = w.substr(t.pat.size());
          if (R.empty())
            while (!w.empty() && w.back() == '0') w.pop_back();
          w = t.res + w;
          b += t.gain + (in ? 0 : -2);
          used[rev(t.pat)]++;
          done = true;
          break;
        }
    // gain is counted from y (zone of 2 or more) or y - 2 (one block)
    if (done) {
      norm();
      if (in) home();
      count(1);
      continue;
    }
    fill(400);
    bool cut = !R.empty();
    string y = w.size() > 900 ? (cut = true, w.substr(0, 900)) : w;
    special[rev(y.substr(0, 14)) + (in ? "" : b < 2 ? " single<2" : " single")]++;
    ll k = min(b, (ll)8), ex = b - k;
    string x = rev(y);
    for (ll i = 0; i < k; i++) x += "10";
    if (in) x += T0 + bl(8);
    bool h = false;
    string z = cellsweep(x, cut, h);
    if (h) {
      printf("HALT width %s sweeps %s b=%s defect ..%s\n", num(width).c_str(), num(sweeps).c_str(), num(b).c_str(),
             rev(y.substr(0, 60)).c_str());
      break;
    }
    z = rev(z);
    if (in) {
      string e = rev(T0 + bl(6));
      if (z.compare(0, e.size(), e)) {
        fprintf(stderr, "odd %s <- %s\n", rev(z.substr(0, 80)).c_str(), x.c_str());
        return 2;
      }
      z = z.substr(e.size());
    }
    if (w.size() > y.size()) z += w.substr(y.size());
    if (ex) {
      ll r = 0;
      while (z.compare(2 * r, 2, "01") == 0) r++;
      if (r < 5) {
        fprintf(stderr, "odd b\n");
        return 2;
      }
    }
    b = ex;
    w = z;
    norm();
    if (in) home();
    count(1);
  }
  auto P = [](ll x) { return num(x); };
  {
    string o = "L:";
    for (Run r : L) o += " " + P(r.v) + "^" + P(r.n);
    o += " | b=" + P(b) + " w=" + w + " R:";
    for (size_t i = R.size(); i--;) o += string(" ") + R[i].k + P(R[i].v) + "^" + P(R[i].n);
    fprintf(stderr, "%s\n", o.c_str());
  }
  fprintf(stderr, "end: width 10^%.1f fronts %ld jumps %s\n", lg(width), fronts, num(jumps).c_str());
  for (auto &k : near_) fprintf(stderr, "stops in a chain of length %d: %ld\n", k.first, k.second);
  for (auto &k : kinds) fprintf(stderr, "stopped at ..%s: %ld\n", k.first.c_str(), k.second);
  for (auto &k : used) fprintf(stderr, "turn %s: %s\n", k.first.c_str(), num(k.second).c_str());
  for (auto &k : special) fprintf(stderr, "cell sweep at %s: %s\n", k.first.c_str(), num(k.second).c_str());
}
