// Halting zones: a random walk among zones whose next round halts (from one that does), and how much of each the machine can build.
//   g++ -O2 -o halting_zones halting_zones.cpp && ./halting_zones SEED SECONDS MINCELLS MAXCELLS "3 8 3 11 2 2 12 2 2 6 2 3" [AUTOMATON_FILE]
// Prints the remainder n mod 8 and the blocks of the part of the zone that is read. With an automaton from zone_stack.cpp, " | "
// marks the longest ending that the automaton can build; the blocks left of it are the part that is missing.
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> V;
static const char* M = "1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA";
int W[6][2], DD[6][2], NX[6][2];
static unsigned char T[1 << 17];
// returns 1 halt,0 done; dep=min pos reached (cells from right end read), body units n = 16+r+8*(len/24)
int rnd(const V& s, int r, long& K, int& rd) {
  int len = 0;
  for (int x : s) len += x + 1;
  int n = 16 + r + 8 * (len / 24);
  const int lo = 600;
  static int top = 65535;
  fill(T, T + top + 8, 0);
  int p = lo;
  for (int x : s) {
    for (int j = 0; j < x; j++) T[p++] = 1;
    T[p++] = 0;
  }
  int z = p;
  int mn = p;
  for (int i = 0; i < n; i++) {
    T[p++] = 1;
    T[p++] = 1;
    T[p++] = 0;
  }
  T[p++] = 0;
  T[p++] = 1;
  int hi = p, st = 0;
  for (long k = 0; k < 20000000; k++) {
    int b = T[p];
    if (NX[st][b] < 0) {
      top = hi;
      K = k;
      rd = z - mn;
      return 1;
    }
    T[p] = W[st][b];
    p += DD[st][b];
    st = NX[st][b];
    if (p < mn) {
      mn = p;
      if (p < 5) {
        top = hi;
        return 3;
      }
    }
    if (p > hi) {
      hi = p;
      if (p > 65000) {
        top = 65535;
        return 3;
      }
      if (st == 0 && T[p - 1] == 1 && T[p - 2] == 0) {
        int e = p - 2, u = 0;
        while (e - 3 >= 5 && !T[e - 1] && T[e - 2] && T[e - 3]) e -= 3, u++;
        if (u >= 8) {
          top = hi;
          return 0;
        }
      }
    }
  }
  top = hi;
  return 3;
}
int cells(const V& s) {
  int l = 0;
  for (int x : s) l += x + 1;
  return l;
}
bool good(const V& s) {
  if (s.empty() || s[0] % 3 || s[0] < 3 || s.back() < 3) return 0;
  for (size_t i = 1; i < s.size(); i++)
    if (s[i] % 3 == 1 || s[i] < 2) return 0;
  return 1;
}

struct Au {
  unordered_map<long, vector<int>> bw;
  vector<vector<pair<int, int>>> in;
  map<int, vector<int>> any;
} A;
int NN = 0;
void load(const char* f) {
  ifstream i(f);
  string t;
  while (i >> t) {
    int a, b, d;
    if (t == "E") {
      i >> a >> b >> d;
      NN = max(NN, max(a, d) + 1);
      if ((int)A.in.size() < NN) A.in.resize(NN + NN / 2);
      A.in[d].push_back({b, a});
      A.any[b].push_back(a);
    } else
      i >> a;
  }
  for (auto& x : A.any) {
    sort(x.second.begin(), x.second.end());
    x.second.erase(unique(x.second.begin(), x.second.end()), x.second.end());
  }
}
// cost of the part left of the longest readable suffix
double brk(const V& s, int& suf) {
  vector<int> cur{1}, nx;
  static vector<int> mk;
  static int stamp = 0;
  mk.resize(A.in.size(), 0);
  int i = (int)s.size() - 1;
  for (; i >= 0; i--) {
    nx.clear();
    stamp++;
    for (int q : cur)
      for (auto& e : A.in[q])
        if (e.first == s[i] && mk[e.second] != stamp) {
          mk[e.second] = stamp;
          nx.push_back(e.second);
        }
    if (nx.empty()) break;
    cur.swap(nx);
  }
  suf = s.size() - 1 - i;
  if (i < 0) {
    for (int q : cur)
      if (q == 0) return 0;
    return .5;
  }
  double c = 1;
  for (int j = 0; j <= i; j++) c += s[j] == 2 ? .15 : 1;
  return c;
}
int main(int c, char** v) {
  for (int i = 0; i < 6; i++)
    for (int b = 0; b < 2; b++) {
      const char* s = M + 7 * i + 3 * b;
      NX[i][b] = s[2] == '-' ? -1 : s[2] - 'A';
      W[i][b] = s[0] - '0';
      DD[i][b] = s[1] == 'R' ? 1 : -1;
    }
  int seed = atoi(v[1]);
  double TL = atof(v[2]);
  mt19937 g(seed);
  V s;
  istringstream is(v[5]);
  int x;
  while (is >> x) s.push_back(x);
  long K;
  int rd, r = -1;
  for (int q = 0; q < 8; q++)
    if (rnd(s, q, K, rd) == 1) r = q;
  if (c > 6) load(v[6]);
  if (r < 0) {
    puts("start does not halt");
    return 1;
  }
  set<V> H;
  auto t0 = time(0);
  static const int B[] = {2, 2, 2, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20};
  int lo = atoi(v[3]), hi = atoi(v[4]);
  V s0 = s;
  int since = 0;
  while (time(0) - t0 < TL) {
    if (++since > 3000) {
      since = 0;
      s = s0;
    }
    V t = s;
    int m = 1 + g() % 3;
    while (m--) {
      int o = g() % 6, i = g() % t.size();
      if (g() % 3) i = g() % (1 + t.size() / 2);
      if (o == 0 && t.size() > 1)
        t.erase(t.begin() + i);
      else if (o == 1)
        t[i] = B[g() % 16];
      else if (o == 2)
        t.insert(t.begin() + i, B[g() % 16]);
      else if (o == 3) {
        int l = 1 + g() % 6;
        if (i + l < (int)t.size()) t.erase(t.begin() + i, t.begin() + i + l);
      } else if (o == 4) {
        int l = 1 + g() % 8;
        t.insert(t.begin() + i, l, 2);
      } else {
        int l = 1 + g() % 4;
        V q;
        for (int j = 0; j < l; j++) q.push_back(B[g() % 16]);
        t.insert(t.begin() + i, q.begin(), q.end());
      }
    }
    if (!good(t) || cells(t) > hi || (cells(t) < lo && cells(t) < cells(s))) continue;
    if (rnd(t, r, K, rd) == 1) {
      s = t; /* keep only the part read */
      int u = 0;
      size_t a = t.size();
      while (a > 0 && u < rd + 2) u += t[--a] + 1;
      if (a == 0 || u >= rd + 2) {
        V w(t.begin() + a, t.end());
        H.insert(w);
      }
    }
  }
  for (auto& w : H) {
    int sf = 0;
    if (c > 6) brk(w, sf);
    printf("r%d", r);
    for (int i = 0; i < (int)w.size(); i++) printf("%s%d", i == (int)w.size() - sf ? " | " : " ", w[i]);
    puts("");
  }
}
