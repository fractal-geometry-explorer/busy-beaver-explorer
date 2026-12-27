// Every way out of the tidy states with the left stack read lazily: starts where the list runs out, runs the
// exact two-list machine, and branches over the next tidy frame (z in 3, 7, .. ; b in 1, 3, ..) each time the
// known stack is used up. A branch ends when the state is tidy again, at a halt, after CAP moves, or after
// DEPTH frames.
//   g++ -O3 -o lazyleft lazyleft.cpp; ./lazyleft DEPTH CAP ZMAX 0 M NZ NB q   (NZ <= 3 values of z, NB <= 16
//   of b)
// exact macro machine, massive random clean starts
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
typedef long long L;
const L INF = 1LL << 60;
struct F {
  L z, b;
};
typedef std::vector<F> S;
typedef std::vector<L> V;
static void land(S &st, L z, L nb, V &R) {
  if (z == 0 && st.empty())
    throw 1;
  L x = R.back();
  R.pop_back();
  if (z == 0)
    st.back().b += nb + x;
  else
    st.push_back({z, nb + x});
}
static bool go(S &st, V &R, char s) { // true=halt
  for (;;) {
    if (st.empty())
      throw 1;
    F f = st.back();
    L z = f.z, b = f.b;
    while (b > 0) {
      if (s == 'C') {
        R.back() += 1;
        s = 'E';
      } else {
        R.push_back(0);
        s = 'C';
      }
      b--;
    }
    st.pop_back();
    if (s == 'C') {
      land(st, z - 1, 1, R);
      return false;
    }
    R.push_back(0);
    z -= 1;
    bool cont = false;
    for (;;) {
      if (z > 0) {
        R.back() += 1;
        z--;
        if (z == 0) {
          cont = true;
          break;
        }
        land(st, z - 1, 1, R);
        return false;
      }
      if (st.empty())
        throw 1;
      L z0 = st.back().z, c = st.back().b;
      if (c >= 2) {
        L x = R.back();
        R.pop_back();
        L nx = R.back();
        R.pop_back();
        L k = 2 + x;
        st.back().b = c - 2;
        R.push_back(3 + nx);
        if (k == 2) {
          if (c == 2) {
            st.pop_back();
            land(st, z0 - 1, 1, R);
            return false;
          }
          cont = true;
          break;
        }
        if (c == 2) {
          st.pop_back();
          land(st, z0 + k - 3, 1, R);
          return false;
        }
        land(st, k - 3, 1, R);
        return false;
      }
      st.pop_back();
      R.back() += 1;
      if (z0 == 1)
        return true;
      R.back() += 2;
      z = z0 - 2;
    }
    if (cont) {
      s = 'C';
      continue;
    }
  }
}
static bool step(S &st, V &a) {
  if (a.empty()) {
    a.push_back(2);
    return go(st, a, 'E');
  }
  L x = a.back();
  a.pop_back();
  L n = 0;
  if (!a.empty()) {
    n = a.back();
    a.pop_back();
  }
  if (st.empty())
    throw 1;
  if (x == 1) {
    a.push_back(3 + n);
    return go(st, a, 'C');
  }
  if (x == 2)
    st.back().b += 4 + n;
  else
    st.push_back({x - 2, 4 + n});
  return false;
}

#include <map>
static long nodes = 0, halts = 0, cleaned = 0, capd = 0, cut = 0;
static long ends[64][8];
static long byd[32];
static int DM, CAP;
static bool clean(const S &s, const V &a) {
  if (a.empty() || a[0] % 4 != 2)
    return false;
  for (size_t i = 1; i < a.size(); i++)
    if (a[i] % 4 != 1)
      return false;
  for (size_t i = 0; i + 1 < s.size(); i++)
    if (s[i].z % 4 != 3 || s[i].b % 2 == 0)
      return false;
  if (s.empty())
    return true;
  const F &t = s.back();
  if (t.z % 4 == 3 && t.b % 2 == 1)
    return t.b > 1 || a.back() > 1;
  return t.z % 4 == 0 && t.b == 2 && a.back() == 1;
}
static void pr(const S &s, const V &a) {
  for (auto &f : s)
    printf(" %lld:%lld", f.z, f.b);
  printf(" |");
  for (int j = a.size() - 1; j >= 0; j--)
    printf(" %lld", a[j]);
}
static std::vector<F> rev;
static L zs[] = {3, 7, 11}, bs[] = {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31};
static int NZ = 2, NB = 2;
static S s00;
static V a00;
static void dfs(S st, V a, int d, int e, int steps) {
  nodes++;
  byd[d]++;
  for (;;) {
    S s0 = st;
    V a0 = a;
    bool h;
    bool em = a.empty();
    try {
      h = step(st, a);
    } catch (int) {
      if (d >= DM) {
        cut++;
        if (getenv("SH")) {
          printf("CUT e=%d", e);
          pr(s0, a0);
          puts("");
        }
        ends[d][e > 7 ? 7 : e]++;
        return;
      }
      for (int i = 0; i < NZ; i++)
        for (int j = 0; j < NB; j++) {
          S s1 = s0;
          s1.insert(s1.begin(), F{zs[i], bs[j]});
          rev.push_back({zs[i], bs[j]});
          dfs(s1, a0, d + 1, e, steps);
          rev.pop_back();
        }
      return;
    }
    if (em)
      e++;
    steps++;
    if (h) {
      halts++;
      if (halts <= 10) {
        printf("HALT d=%d e=%d steps %d:", d, e, steps);
        for (int i = rev.size() - 1; i >= 0; i--)
          printf(" %lld:%lld", rev[i].z, rev[i].b);
        pr(s00, a00);
        puts("");
      }
      return;
    }
    if (clean(st, a) && steps > 1) {
      cleaned++;
      return;
    }
    if (steps > CAP) {
      capd++;
      return;
    }
  }
}
int main(int c, char **v) {
  setvbuf(stdout, 0, _IOLBF, 0);
  DM = atoi(v[1]);
  CAP = atoi(v[2]);
  int zM = atoi(v[3]), M0 = atoi(v[4]), M = atoi(v[5]);
  NZ = atoi(v[6]);
  NB = atoi(v[7]);
  // starts: every clean state whose next step leaves the clean set
  std::vector<std::pair<S, V>> W;
  for (int z = 3; z <= zM; z += 4)
    for (int b = 1; b <= 2 * M + 1; b += 2)
      for (int l = 2; l <= 10; l += 4)
        for (int x = 0; x <= 9; x += (x ? 4 : 1)) {
          V a;
          a.push_back(l);
          if (x)
            a.push_back(x);
          W.push_back({S{{z, b}}, a});
        }
  for (int z = 2; z <= zM + 1; z++)
    if (z % 4 == 0 || z % 4 == 2)
      for (int l = 2; l <= 10; l += 4) {
        V a;
        a.push_back(l);
        a.push_back(1);
        W.push_back({S{{z, z % 4 == 0 ? 2 : 1}}, a});
      }
  long tot = 0, bad = 0;
  for (auto &w : W) {
    S s = w.first;
    V a = w.second;
    bool h = false;
    try {
      h = step(s, a);
      if (!clean(s, a) && a.empty()) {
        h = step(s, a);
      }
    } catch (int) {
      s = w.first;
      a = w.second;
    }
    if (h) {
      puts("halt at start");
      continue;
    }
    if (clean(s, a))
      continue;
    s00 = w.first;
    a00 = w.second;
    long n0 = nodes, h0 = halts, c0 = cleaned, p0 = capd, u0 = cut;
    memset(ends, 0, sizeof ends);
    dfs(w.first, w.second, 0, 0, 0);
    tot++;
    if (halts > h0 || capd > p0 || nodes - n0 > 2000000000 || (int)v[8][0] == 'v') {
      pr(s00, a00);
      printf(" => nodes %ld halts %ld cleaned %ld cap %ld cut %ld ends", nodes - n0, halts - h0, cleaned - c0,
             capd - p0, cut - u0);
      for (int e = 0; e < 8; e++)
        printf(" %ld", ends[DM][e]);
      puts("");
    }
  }
  printf("starts %ld nodes %ld halts %ld cleaned %ld cap %ld cut %ld by depth:", tot, nodes, halts, cleaned,
         capd, cut);
  for (int i = 0; i <= DM; i++)
    printf(" %ld", byd[i]);
  puts("");
}
