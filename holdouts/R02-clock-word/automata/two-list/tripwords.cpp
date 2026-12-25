// Exhaustive trips on the word language L1 (runs of 1s of length 1 or 2 mod 4, single 0s, the last run 2 mod
// 4) of the T14 machines, on the exact two-list machine: prints every word whose trip halts.
//   g++ -O3 -o tripwords tripwords.cpp; ./tripwords FROM TO D [PART PARTS]
// FROM..TO: number of cells; D: at most D inner runs of length 2 mod 4; PART of PARTS shares the work.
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
struct Out {
  int m;
  L r;
  V q;
};
static void land(S &st, L z, L nb, V &R) {
  if (z == 0 && st.empty()) {
    Out o;
    o.m = 4;
    o.r = nb + R.back();
    o.q = V(R.begin(), R.end() - 1);
    throw o;
  }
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
      if (st.empty()) {
        Out o;
        o.m = 6;
        o.r = R.back();
        o.q = V(R.begin(), R.end() - 1);
        throw o;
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
      if (st.empty()) {
        Out o;
        o.m = 5;
        o.r = R.back();
        o.q = V(R.begin(), R.end() - 1);
        throw o;
      }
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

#include <map>
#include <string>
static bool inL1(const V &a) {
  if (a.empty())
    return false;
  if (a[0] % 4 != 2)
    return false;
  for (L x : a)
    if (x % 4 != 1 && x % 4 != 2)
      return false;
  return true;
}

static long tot = 0, h = 0, bad = 0, out2 = 0;
static int part, parts, DM;
static V w;
static void chk() {
  if (tot++ % parts != part)
    return;
  V a = w;
  L f = a.back();
  a.pop_back();
  S st;
  st.push_back({3, 4 + f});
  try {
    for (int i = 0; i < 200000; i++) {
      if (::step(st, a)) {
        h++;
        printf("HALT W =");
        for (int j = w.size() - 1; j >= 0; j--)
          printf(" %lld", w[j]);
        puts("");
        return;
      }
      if (a.size() > 5000)
        break;
    }
    bad++;
  } catch (Out &o) {
    int d = 0;
    for (size_t i = 1; i < o.q.size(); i++)
      d += o.q[i] % 4 == 2;
    if (d > DM)
      out2++;
  }
}
static void rec(int left, int d) {
  for (int r = 1; r <= left; r++) {
    if (r % 4 != 1 && r % 4 != 2)
      continue;
    if (w.empty() && r % 4 != 2)
      continue;
    int e = d + (!w.empty() && r % 4 == 2);
    if (e > DM)
      continue;
    if (r != left && left - r < 2)
      continue;
    w.push_back(r);
    if (r == left)
      chk();
    else
      rec(left - r - 1, e);
    w.pop_back();
  }
}
// every word of L1 with FROM..TO cells and at most DM inner runs of length 2 mod 4: one trip each
int main(int c, char **v) {
  setvbuf(stdout, 0, _IOLBF, 0);
  int a = atoi(v[1]), b = atoi(v[2]);
  DM = atoi(v[3]);
  part = c > 4 ? atoi(v[4]) : 0;
  parts = c > 5 ? atoi(v[5]) : 1;
  for (int n = a; n <= b; n++) {
    tot = h = bad = out2 = 0;
    rec(n, 0);
    printf("cells %d inner<=%d words %ld (part %d of %d) halts %ld unfinished %ld returns with more %ld\n", n,
           DM, tot, part, parts, h, bad, out2);
  }
}
