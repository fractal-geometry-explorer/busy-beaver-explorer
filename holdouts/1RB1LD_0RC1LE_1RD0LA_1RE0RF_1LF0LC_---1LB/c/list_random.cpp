// The list map of 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB (see py/list_map.py) with 128-bit numbers and cycle
// jumps, started from random lists.
//   list_random phases SEED SECONDS   starts (0,2) (0,3)^k (2,m) + one of the three right ends, k and m up to 10^14,
//                                     each run until a number passes 10^33
//   list_random words SEED SECONDS    starts (0,2) + 2 to 5 random letters, 1,200 list steps each (6,000 after an
//   unusual one)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
typedef __int128 I;
typedef unsigned long long u64;
struct It {
  int z;
  I c, n;
};  // left items: z=-1, c=value
struct S {
  int m;
  I b;
  int z;
  I c;
  vector<It> L, R;
};  // z=-1: cur empty
enum { D, C, F, Lm };
static const int B = 24;
string str(I v) {
  if (v == 0) return "0";
  string s;
  bool g = v < 0;
  if (g) v = -v;
  while (v) {
    s += char('0' + (int)(v % 10));
    v /= 10;
  }
  if (g) s += '-';
  return string(s.rbegin(), s.rend());
}
void push(vector<It>& T, int z, I c, I n = 1) {
  if (!T.empty() && T.back().z == z && T.back().c == c)
    T.back().n += n;
  else
    T.push_back({z, c, n});
}
bool pop(vector<It>& T, It& x) {
  if (T.empty()) return false;
  x = T.back();
  if (--T.back().n == 0) T.pop_back();
  return true;
}
void pull(S& s) {
  It x;
  if (pop(s.R, x)) {
    s.z = x.z + 1;
    s.c = x.c;
  } else
    s.z = -1, s.c = 0;
}
string show(const S& s) {
  string o = "[";
  for (auto& x : s.L) o += str(x.c) + (x.n > 1 ? "^" + str(x.n) : "") + " ";
  o += "] ";
  o += "DCFL"[s.m];
  o += str(s.b) + " (" + to_string(s.z) + "," + str(s.c) + ") [";
  for (int i = s.R.size() - 1; i >= 0; i--)
    o += to_string(s.R[i].z) + "." + str(s.R[i].c) + (s.R[i].n > 1 ? "^" + str(s.R[i].n) : "") + " ";
  return o + "]";
}
int step(S& s) {
  It x;  // 0 ok, 1 halt, 2 outside the rules
  if (s.m == C) {
    if (s.z) {
      push(s.L, -1, s.b - 1);
      s.m = D;
      s.b = 1;
      if (s.z > 0) s.z--;
    } else {
      s.b += s.c + 3;
      pull(s);
    }
  } else if (s.m == D) {
    if (s.z < 0 || s.z >= 3) {
      if (s.b != 1) return 2;
      if (!pop(s.L, x)) return 1;
      if (s.z >= 3) push(s.R, s.z - 3, s.c);
      s.m = F;
      s.b = x.c + 1;
      s.z = 0;
      s.c = 1;
    } else if (s.z == 0) {
      s.b += s.c + 2;
      s.m = C;
      pull(s);
    } else if (s.z == 1) {
      if (s.c == 0) return 2;
      s.m = Lm;
      s.b++;
      s.c--;
    } else {
      s.m = F;
      s.b++;
      s.z = 0;
      s.c++;
    }
  } else if (s.m == F) {
    if (s.b >= 3) {
      s.m = Lm;
      s.b -= 3;
      s.z = 1;
      s.c += 2;
    } else if (s.b == 2) {
      if (!pop(s.L, x)) return 1;
      s.b = x.c + 1;
      s.c += 3;
    } else {
      s.m = C;
      if (pop(s.L, x)) {
        s.b = x.c + 1;
        s.c++;
      }
    }
  } else {
    if (s.b >= 3) {
      s.m = C;
      s.b -= 2;
      s.z++;
    } else {
      bool h = pop(s.L, x);
      int b = (int)s.b;
      if (h)
        s.b = x.c + 2;
      else
        s.b = 1;
      s.m = b == 0 ? D : b == 1 ? C : Lm;
      if (b == 2) s.z += 2;
    }
  }
  return 0;
}
struct Rec {
  int m, z, lt, rz, rt;
  int bk, ck;
  size_t nl, nr;
  I v[4];
};
int mk(I v) { return v >= B ? -1 : (int)v; }
struct Run {
  S s;
  vector<Rec> h;
  unordered_map<u64, pair<vector<I>, vector<I>>> ev;
  long n = 0, jumps = 0;
  void flat(vector<I>& v, u64& k) {
    k = 1469598103934665603ull;
    auto mix = [&](u64 a) {
      k ^= a + 0x9E3779B97F4A7C15ull;
      k *= 1099511628211ull;
      k ^= k >> 29;
    };
    auto val = [&](I a) {
      v.push_back(a);
      mix(mk(a) + 7);
    };
    mix(s.m);
    val(s.b);
    mix(s.z + 3);
    if (s.z >= 0) val(s.c);
    for (auto& x : s.L) {
      val(x.c);
      val(x.n);
    }
    mix(12345);
    for (auto& x : s.R) {
      mix(x.z);
      val(x.c);
      val(x.n);
    }
  }
  void event() {
    vector<I> v;
    u64 k;
    flat(v, k);
    auto it = ev.find(k);
    if (it == ev.end()) {
      if (ev.size() > 400) ev.clear();
      ev[k] = {v, {}};
      return;
    }
    auto& o = it->second;
    if (o.first.size() != v.size()) return;
    vector<I> d(v.size());
    bool any = false;
    for (size_t i = 0; i < v.size(); i++) {
      d[i] = v[i] - o.first[i];
      any |= d[i] != 0;
    }
    if (any && d == o.second) {
      I t = -1;
      for (size_t i = 0; i < v.size(); i++)
        if (d[i] < 0) {
          I q = (v[i] - B - 10) / (-d[i]);
          if (v[i] < B + 10) q = 0;
          if (t < 0 || q < t) t = q;
        }
      if (t > 0) {
        for (size_t i = 0; i < v.size(); i++) v[i] += t * d[i];
        size_t j = 0;
        s.b = v[j++];
        if (s.z >= 0) s.c = v[j++];
        for (auto& x : s.L) {
          x.c = v[j++];
          x.n = v[j++];
        }
        for (auto& x : s.R) {
          x.c = v[j++];
          x.n = v[j++];
        }
        ev.clear();
        h.clear();
        jumps++;
        return;
      }
    }
    o = {v, d};
  }
  int one() {
    if (s.m == D && (s.z < 0 || s.z >= 2)) event();
    int r = step(s);
    n++;
    if (r) return r;
    Rec k;
    k.m = s.m;
    k.z = s.z;
    k.bk = mk(s.b);
    k.ck = s.z < 0 ? -2 : mk(s.c);
    k.lt = s.L.empty() ? -9 : mk(s.L.back().c) * 1;
    k.rz = s.R.empty() ? -9 : s.R.back().z;
    k.rt = s.R.empty() ? -9 : mk(s.R.back().c);
    k.nl = s.L.size();
    k.nr = s.R.size();
    k.v[0] = s.b;
    k.v[1] = s.z < 0 ? 0 : s.c;
    k.v[2] = s.L.empty() ? 0 : s.L.back().n;
    k.v[3] = s.R.empty() ? 0 : s.R.back().n;
    for (int i = (int)h.size() - 1; i >= 0; i--) {
      Rec& o = h[i];
      if (o.nl < k.nl || o.nr < k.nr) break;
      if (o.m == k.m && o.z == k.z && o.bk == k.bk && o.ck == k.ck && o.lt == k.lt && o.rz == k.rz && o.rt == k.rt &&
          o.nl == k.nl && o.nr == k.nr) {
        if (k.lt == -1 || k.rt == -1) break;
        I t = -1;
        for (int j = 0; j < 4; j++) {
          I d = k.v[j] - o.v[j];
          if (d < 0) {
            I q = k.v[j] - (j < 2 ? B : 3);
            q = q < 0 ? 0 : q / (-d);
            if (t < 0 || q < t) t = q;
          }
        }
        if (t > 0) {
          for (int j = 0; j < 4; j++) k.v[j] += t * (k.v[j] - o.v[j]);
          s.b = k.v[0];
          if (s.z >= 0) s.c = k.v[1];
          if (!s.L.empty()) s.L.back().n = k.v[2];
          if (!s.R.empty()) s.R.back().n = k.v[3];
          h.clear();
          return 0;
        }
        break;
      }
    }
    h.push_back(k);
    if (h.size() > 14) h.erase(h.begin());
    return 0;
  }
};
typedef tuple<int, int, int> Ev;  // state, b, min(z,3)
typedef tuple<int, int, int> Ev;  // rule, b, min(z, 3) when no block is left of the head
// the 26 situations met by the run from blank tape (py/list_map.py far)
static const set<Ev> USUAL = {{C, 1, 0},  {C, 1, 1},  {C, 1, 3},  {C, 4, 3},   {C, 5, 2},  {C, 5, 3},  {C, 6, 2},
                              {C, 10, 3}, {C, 11, 1}, {C, 11, 3}, {C, 12, 1},  {F, 1, 0},  {F, 4, 0},  {F, 5, 0},
                              {F, 10, 0}, {F, 11, 0}, {Lm, 1, 1}, {Lm, 1, 3},  {Lm, 2, 1}, {Lm, 2, 3}, {Lm, 6, 3},
                              {Lm, 7, 1}, {Lm, 7, 3}, {Lm, 8, 1}, {Lm, 12, 3}, {Lm, 13, 3}};
static bool usual(const S& s) { return s.z < 0 || USUAL.count(Ev(s.m, s.b > 99 ? 99 : (int)s.b, min(s.z, 3))); }

int main(int ac, char** av) {
  if (ac < 4) return puts("usage: list_random phases|words SEED SECONDS"), 1;
  bool words = av[1][0] == 'w';
  mt19937_64 rng(atoi(av[2]));
  double lim = atof(av[3]);
  auto now = [] { return (double)clock() / CLOCKS_PER_SEC; };
  // the three right ends seen in the run, nearest letter first
  vector<vector<pair<int, int>>> ends = {
      {{0, 3}, {0, 12}, {0, 3}, {2, 2}}, {{0, 2}, {0, 2}, {2, 2}, {2, 2}, {0, 3}, {2, 2}}, {{2, 7}, {0, 3}, {2, 2}}};
  I cap = 1;
  for (int i = 0; i < 33; i++) cap *= 10;
  long starts = 0, steps = 0, jumps = 0, events = 0, unusual = 0, halts = 0, outside = 0;
  double t0 = now();
  while (now() - t0 < lim) {
    Run r;
    S& s = r.s;
    s.m = F, s.b = 1, s.z = 0, s.c = 7;
    if (words) {  // (0,2) and 2 to 5 random letters
      int n = 2 + rng() % 4;
      for (int i = 0; i < n; i++) {
        int z = rng() % 3, top = rng() % 4 ? 14 : 40;
        push(s.R, z, 1 + rng() % top);
      }
    } else {  // (0,2) (0,3)^k (2,m) and a right end, k and m random up to 10^14
      auto big = [&] { return (I)pow(10, uniform_real_distribution<double>(0.5, 14)(rng)); };
      auto& e = ends[rng() % 3];
      for (int i = e.size() - 1; i >= 0; i--) push(s.R, e[i].first, e[i].second);
      push(s.R, 2, big());
      push(s.R, 0, 3, big());
    }
    push(s.R, 0, 2);
    string s0 = show(s);
    bool odd = false;
    starts++;
    for (long n = 1;; n++) {
      if (s.L.empty()) {
        events++;
        if (!usual(s) && !odd) {
          odd = true, unusual++;
          if (!words) printf("unusual: %s from %s\n", show(s).c_str(), s0.c_str());
        }
      }
      int x = r.one();
      if (x == 1) halts++, printf("HALT after %ld list steps from %s\n", r.n, s0.c_str());
      if (x == 2) outside++;
      if (x || (words && n > (odd ? 6000 : 1200))) break;
      if (!words && n % 1024 == 0) {
        bool stop = now() - t0 > lim;
        for (auto* T : {&s.L, &s.R})
          for (auto& y : *T) stop |= y.c > cap || y.n > cap;
        if (stop) break;
      }
    }
    steps += r.n, jumps += r.jumps;
  }
  printf(
      "%s, seed %s: %ld starts, %ld list steps, %ld long jumps, %ld times with no block left of the head;\n"
      "  starts that reach a situation outside the 26: %ld, halts: %ld, outside the rules: %ld\n",
      av[1], av[2], starts, steps, jumps, events, unusual, halts, outside);
}
