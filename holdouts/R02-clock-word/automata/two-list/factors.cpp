// Word languages given by K neighbouring runs (classes 1, 5, 9+, 2, 6, 10+): starts from the tidy lists,
// draws random lists whose neighbours are all known, runs them from the plain left end and adds the
// neighbours of the lists met there.
//   g++ -O3 -o factors factors.cpp; ./factors SEED K CASES
// exact macro machine, massive random clean starts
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

#include <set>
#include <string>
static int K;
static int code(L x) {
  return x == 1 ? 1 : x == 5 ? 2 : x % 4 == 1 ? 3 : x == 2 ? 4 : x == 6 ? 5 : x % 4 == 2 ? 6 : 7;
}

typedef unsigned long long U;
static std::vector<U> FL;
static std::set<U> F;
// factor: K codes read from the far end towards the front, padded with 0 = end marker
static bool addw(const V &a, std::vector<U> *nw) {
  bool b = false;
  U k = 0, mask = (1ULL << (3 * K)) - 1;
  for (L x : a) {
    k = (k << 3 | code(x)) & mask;
    if (F.insert(k).second) {
      b = true;
      if (nw)
        nw->push_back(k);
    }
  }
  return b;
}
int main(int c, char **v) {
  setvbuf(stdout, 0, _IOLBF, 0);
  std::mt19937_64 g(atoi(v[1]));
  K = atoi(v[2]);
  long cases = atol(v[3]);
  L tab[8][5] = {{0},
                 {1, 1, 1, 1, 1},
                 {5, 5, 5, 5, 5},
                 {9, 9, 13, 17, 21},
                 {2, 2, 2, 2, 2},
                 {6, 6, 6, 6, 6},
                 {10, 10, 14, 18, 22},
                 {0}};
  // tidy factors
  {
    std::vector<U> q;
    U mask = (1ULL << (3 * K)) - 1;
    for (int e = 4; e < 7; e++) {
      q.push_back(e);
      F.insert(e);
    }
    while (q.size()) {
      U k = q.back();
      q.pop_back();
      for (int x = 1; x < 4; x++) {
        U n = (k << 3 | x) & mask;
        if (F.insert(n).second)
          q.push_back(n);
      }
    }
  }
  size_t f0 = F.size();
  printf("tidy factors %zu\n", f0);
  long h = 0, last = 0;
  std::vector<long> hist;
  U mask = (1ULL << (3 * K)) - 1;
  for (long k = 0; k < cases; k++) {
    V a;
    U s = 0;
    int n = 2 + g() % 14;
    for (int t = 0; t < n; t++) {
      int ok[7], m = 0;
      for (int x = 1; x < 7; x++)
        if (F.count((s << 3 | x) & mask)) {
          ok[m++] = x;
          if (x >= 4 && t) {
            ok[m - 1] = x;
          }
        }
      if (!m)
        break;
      int x = ok[g() % m];
      a.push_back(tab[x][g() % 5]);
      s = (s << 3 | x) & mask;
    }
    if (a.empty() || a[0] % 4 != 2)
      continue;
    V a0 = a;
    S st;
    st.push_back({INF, (L)(1 + g() % 6)});
    for (int i = 0; i < 400; i++) {
      if (step(st, a)) {
        if (h++ < 12) {
          printf("HALT case %ld factors %zu: ~:b |", k, F.size());
          for (int j = a0.size() - 1; j >= 0; j--)
            printf(" %lld", a0[j]);
          puts("");
        }
        break;
      }
      if (a.size() > 60)
        break;
      if (st.size() == 1 && a.size() && a[0] % 4 == 2) {
        size_t b = F.size();
        addw(a, 0);
        if (F.size() > b)
          last = k;
      }
    }
    if (k % (cases / 8) == cases / 8 - 1)
      printf("  %ld cases: factors %zu halts %ld last new at %ld\n", k + 1, F.size(), h, last);
  }
  double all = 1;
  for (int i = 0; i < K; i++)
    all *= 6;
  printf("K=%d factors %zu of about %.0f\n", K, F.size(), all);
}
