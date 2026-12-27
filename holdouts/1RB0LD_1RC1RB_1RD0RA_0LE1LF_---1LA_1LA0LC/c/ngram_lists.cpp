// n-gram closure of 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC from all lists at once: A on a blank cell, blank tape to
// the left, and to the right any alternating runs, the first of 4j+1 cells and the others of 4u-1 cells (a
// non-deterministic superset of the tapes at the left visits). Cells can remember the last H states that read them.
//   g++ -O2 -o ngram_lists ngram_lists.cpp && ./ngram_lists 10 10 0 8000000     (left cells, right cells, H, cap)
// Tried: 6 6 0, 10 10 0, 14 14 0, 4 4 1, 6 6 1, 8 8 1, 12 12 1, 4 4 2, 6 6 2, 8 8 2, 3 3 3, 4 4 3, 3 3 4: a false halt
// each. 20 20 0 reached the cap of 8 million configurations.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
static const char *M = "1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC";
int W[6][2], D[6][2], N[6][2];
int LW[2], H;
// cell = bit | hist<<1, hist = base 7 digits, most recent lowest
int HM;
int upd(int cell, int s, int nb) {
  int h = cell >> 1;
  h = (h * 7 + s + 1) % HM;
  return nb | h << 1;
}
struct VH {
  size_t operator()(const basic_string<char16_t> &v) const {
    u64 h = 7;
    for (auto x : v)
      h = (h ^ x) * 0x9E3779B97F4A7C15ULL, h ^= h >> 29;
    return h;
  }
};
typedef basic_string<char16_t> St;
struct Sd {
  unordered_map<St, int, VH> id;
  vector<St> rep;
  vector<vector<pair<int, int>>> pre;
  vector<vector<int>> wt;
} S[2];
set<array<int, 2>> ACT[2];
int get(int sd, const St &x) {
  auto it = S[sd].id.find(x);
  if (it != S[sd].id.end())
    return it->second;
  int i = S[sd].rep.size();
  S[sd].id[x] = i;
  S[sd].rep.push_back(x);
  S[sd].pre.push_back({});
  S[sd].wt.push_back({});
  return i;
}
int nxt(int sd, int i, int cell) {
  St x = S[sd].rep[i];
  x += (char16_t)cell;
  if ((int)x.size() > LW[sd])
    x = x.substr(x.size() - LW[sd]);
  return get(sd, x);
}
struct C {
  int a, b;
  int x;
  char s;
};
int main(int c, char **a) {
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char *p = M + s * 7 + b * 3;
      if (*p == '-') {
        N[s][b] = -1;
        continue;
      }
      W[s][b] = p[0] - '0';
      D[s][b] = p[1] == 'R' ? 1 : -1;
      N[s][b] = p[2] - 'A';
    }
  LW[0] = atoi(a[1]);
  LW[1] = atoi(a[2]);
  H = atoi(a[3]);
  size_t cap = atol(a[4]);
  HM = 1;
  for (int i = 0; i < H; i++)
    HM *= 7;
  vector<C> q;
  unordered_set<u64> seen;
  bool halt = false;
  C hc{};
  auto add = [&](int A, int s, int x, int B) {
    u64 k = ((u64)A << 40) | ((u64)B << 18) | ((u64)x << 3) | s;
    if (!seen.insert(k).second)
      return;
    if (N[s][x & 1] < 0) {
      halt = true;
      hc = {A, B, x, (char)s};
      return;
    }
    q.push_back({A, B, x, (char)s});
  };
  auto succ = [&](const C &e, int z, int cell) {
    int b = e.x & 1, s = e.s, nc = upd(e.x, s, W[s][b]);
    if (D[s][b] > 0)
      add(nxt(0, e.a, nc), N[s][b], cell, z);
    else
      add(z, N[s][b], cell, nxt(1, e.b, nc));
  };
  auto act = [&](int sd, int i, int cell) {
    int n = nxt(sd, i, cell);
    if (!ACT[sd].insert({i, cell}).second)
      return n;
    S[sd].pre[n].push_back({i, cell});
    for (size_t k = 0; k < S[sd].wt[n].size(); k++) {
      C e = q[S[sd].wt[n][k]];
      succ(e, i, cell);
    }
    return n;
  };
  // right: all lists, fresh cells
  vector<int> R;
  {
    int z = 0;
    St blank(LW[1], 0);
    z = get(1, blank);
    act(1, z, 0);
    set<pair<int, int>> gs;
    vector<pair<int, int>> st;
    auto gn = [&](int g, int b) -> int {
      if (g == 0)
        return b ? 1 : 0;
      if (g == 1)
        return b ? -1 : 2;
      if (g == 2)
        return b ? 3 : -1;
      if (g == 3)
        return b ? 1 : 4;
      return b ? 1 : -1;
    };
    gs.insert({z, 0});
    st.push_back({z, 0});
    while (st.size()) {
      auto x = st.back();
      st.pop_back();
      if (x.second == 1)
        R.push_back(x.first);
      for (int b = 0; b < 2; b++) {
        int g = gn(x.second, b);
        if (g < 0)
          continue;
        int y = act(1, x.first, b);
        if (gs.insert({y, g}).second)
          st.push_back({y, g});
      }
    }
  }
  {
    St blank(LW[0], 0);
    int A = get(0, blank);
    act(0, A, 0);
    for (int r : R)
      add(A, 0, 0, r);
  }
  size_t h = 0;
  for (; h < q.size() && !halt && q.size() < cap; h++) {
    C e = q[h];
    int b = e.x & 1, s = e.s, nc = upd(e.x, s, W[s][b]);
    if (D[s][b] > 0) {
      act(0, e.a, nc);
      S[1].wt[e.b].push_back(h);
      for (size_t k = 0; k < S[1].pre[e.b].size(); k++) {
        auto z = S[1].pre[e.b][k];
        succ(e, z.first, z.second);
      }
    } else {
      act(1, e.b, nc);
      S[0].wt[e.a].push_back(h);
      for (size_t k = 0; k < S[0].pre[e.a].size(); k++) {
        auto z = S[0].pre[e.a][k];
        succ(e, z.first, z.second);
      }
    }
  }
  printf("L%s R%s H%s %s configs %zu left %zu right %zu", a[1], a[2], a[3],
         halt            ? "HALT"
         : h == q.size() ? "CLOSED"
                         : "cap",
         q.size(), S[0].rep.size(), S[1].rep.size());
  if (halt) {
    printf(" ");
    for (auto x : S[0].rep[hc.a])
      printf("%d", x & 1);
    printf("[%c%d]", 65 + hc.s, hc.x & 1);
    St r = S[1].rep[hc.b];
    for (size_t i = r.size(); i-- > 0;)
      printf("%d", r[i] & 1);
  }
  puts("");
}
