// Random tidy starts of the two-list machine (twolist.py, tidy), run for a number of moves; prints every
// halt.
//   g++ -O3 -o randstart randstart.cpp; ./randstart SEED CASES MOVES MODE MAXRUNS
// MODE is a sum: 1 frames on the left (else only the bottom one), 2 one interior run of the list replaced by
// 2, 4 the left end as an end of the list leaves it (top 2 mod 4 zeros, one 1), 8 one frame spoiled (these do
// halt). exact macro machine, massive random clean starts
#include <algorithm>
#include <cstdio>
#include <cstdlib>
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
  L x = R.back();
  R.pop_back();
  if (z == 0)
    st.back().b += nb + x;
  else
    st.push_back({z, nb + x});
}
static bool go(S &st, V &R, char s) { // true=halt
  for (;;) {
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
int main(int c, char **v) {
  setvbuf(stdout, 0, _IOLBF, 0);
  std::mt19937_64 g(atoi(v[1]));
  long cases = atol(v[2]), cap = atol(v[3]);
  int mode = atoi(v[4]);
  int nmax = atoi(v[5]);
  long h = 0, capd = 0, z1 = 0;
  long hist[12] = {0};
  for (long k = 0; k < cases; k++) {
    S st;
    V a;
    st.push_back({INF, (L)(1 + g() % 6)});
    if (mode & 1) {
      int nf = g() % 5;
      for (int i = 0; i < nf; i++) {
        L z = 3 + 4 * (g() % 4 ? 0 : g() % 4), b = 1 + 4 * (g() % 4 ? 0 : g() % 4);
        if (i == nf - 1)
          b += 2 * (g() % 3);
        st.push_back({z, b});
      }
    }
    if (mode & 4)
      st.push_back({2 + 4 * (L)(g() % 3 ? 0 : 1 + g() % 3), 1});
    if (mode & 8) {
      int q = 1 + g() % st.size();
      if (q < (int)st.size()) {
        if (g() % 2)
          st[q].b += g() % 4;
        else
          st[q].z += g() % 4 - 2;
      }
    }
    int n = 1 + g() % nmax;
    a.push_back(2 + 4 * (g() % 4 == 0));
    for (int i = 1; i < n; i++)
      a.push_back(1 + 4 * (g() % 2 ? 0 : g() % 4));
    if (mode & 2)
      a[g() % n] = 2;
    S s0 = st;
    V a0 = a;
    int e = 0;
    long i;
    for (i = 0; i < cap; i++) {
      if (step(st, a)) {
        h++;
        int d = 0;
        long x = i;
        while (x > 9) {
          x /= 10;
          d++;
        }
        hist[d]++;
        if (h <= 5) {
          printf("HALT step %ld:", i);
          for (auto &f : s0)
            printf(" %lld:%lld", f.z == INF ? 0 : f.z, f.b);
          printf(" |");
          for (int j = a0.size() - 1; j >= 0; j--)
            printf(" %lld", a0[j]);
          puts("");
        }
        break;
      }
      if (a.size() > 400)
        break;
    }
  }
  printf("mode %d cases %ld halts %ld :", mode, cases, h);
  for (int i = 0; i < 8; i++)
    printf(" %ld", hist[i]);
  puts("");
}
