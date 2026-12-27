// Searches at random for an automaton on the right side that closes, with every left tape allowed and the left side kept exactly.
//
//   rightauto N SEED SECONDS TEMPERATURE
//
// Machine 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD, started in D at the right end of any left tape. An automaton with N states reads the right side
// from the far end towards the head (state 0 reads blank cells and stays there). A node is (automaton state behind the head, machine state, cell
// under the head); the left sides that occur with a node are a regular language, found by saturation: T[x][c] is the set of nodes that remain after
// the nearest left cell c is taken away, OM stands for "any tape". The set is closed without a halt if no node in state C on a 0 is ever reached. The
// search changes one or two transitions at a time and prefers automata in which the first halt takes more rounds to appear.
#include <algorithm>
#include <bitset>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <vector>
using namespace std;
static const struct {
  int w[6][2], d[6][2], s[6][2];
} M = {{{1, 0}, {1, 1}, {0, 1}, {1, 0}, {1, 0}, {1, 0}},    // written
       {{1, 1}, {0, 0}, {0, 0}, {1, 1}, {1, 0}, {0, 0}},    // 1: right
       {{1, 3}, {2, 1}, {-1, 3}, {0, 4}, {3, 5}, {4, 3}}};  // next state
const int NM = 24, XM = NM * 12 + 1, OM = XM - 1;
typedef bitset<XM> B;
const int st0 = 3;
static B T[XM][2];
static char act[XM];
struct Res {
  bool closed;
  long cost;
};
// BFS-like: rounds; cost = number of active facts when a halt becomes active
Res ev(int n, const int de[][2], long cap) {
  for (int i = 0; i < n * 12; i++) T[i][0].reset(), T[i][1].reset(), act[i] = 0;
  int x0 = st0 * 2;
  act[x0] = 1;
  T[x0][0][OM] = T[x0][1][OM] = 1;
  static vector<int> inv[NM];
  for (int q = 0; q < n; q++) inv[q].clear();
  for (int q = 0; q < n; q++)
    for (int c = 0; c < 2; c++) inv[de[q][c]].push_back(q * 2 + c);
  static vector<int> cur, nx;
  static char in[XM];
  memset(in, 0, sizeof in);
  cur = {x0};
  int rounds = 0;
  static vector<int> dep[XM];
  for (int i = 0; i < XM; i++) dep[i].clear();
  static B hasdep[XM];
  for (int i = 0; i < n * 12; i++) hasdep[i].reset();
  long facts = 0;
  auto touch = [&](int y) {
    if (!in[y]) {
      in[y] = 1;
      nx.push_back(y);
    }
  };
  while (cur.size()) {
    rounds++;
    nx.clear();
    for (int x : cur) in[x] = 0;
    for (int x : cur) {
      int q = x / 12, s = x / 2 % 6, r = x & 1;
      if (M.s[s][r] < 0) return {false, rounds * 1000L + min(999L, facts / 20)};
      int w = M.w[s][r], ns = M.s[s][r];
      for (int y : dep[x]) {  // y depends on x through eps
        B n0 = T[y][0] | T[x][0], n1 = T[y][1] | T[x][1];
        if (n0 != T[y][0] || n1 != T[y][1]) {
          T[y][0] = n0;
          T[y][1] = n1;
          facts++;
          touch(y);
        }
      }
      if (M.d[s][r]) {
        for (int e : inv[q]) {
          int y = (e / 2) * 12 + ns * 2 + (e & 1);
          if (!T[y][w][x]) {
            T[y][w][x] = 1;
            act[y] = 1;
            facts++;
            touch(y);
          }
        }
      } else {
        int q2 = de[q][w];
        for (int c = 0; c < 2; c++) {
          B& src = T[x][c];
          if (src.none()) continue;
          int y = q2 * 12 + ns * 2 + c;
          bool ch = !act[y];
          act[y] = 1;
          for (int z = src._Find_first(); z < XM; z = src._Find_next(z)) {
            if (z == OM) {
              if (!T[y][0][OM] || !T[y][1][OM]) {
                T[y][0][OM] = T[y][1][OM] = 1;
                ch = true;
              }
            } else {
              if (!hasdep[z][y]) {
                hasdep[z][y] = 1;
                dep[z].push_back(y);
              }
              B n0 = T[y][0] | T[z][0], n1 = T[y][1] | T[z][1];
              if (n0 != T[y][0] || n1 != T[y][1]) {
                T[y][0] = n0;
                T[y][1] = n1;
                ch = true;
              }
            }
          }
          if (ch) {
            facts++;
            touch(y);
          }
        }
      }
    }
    cur = nx;
  }
  return {true, 1L << 40};
}
int main(int c, char** v) {
  if (c < 5) {
    puts("usage: rightauto N SEED SECONDS TEMPERATURE");
    return 1;
  }
  int n = atoi(v[1]);
  mt19937_64 R(atoi(v[2]));
  int lim = atoi(v[3]);
  double T1 = atof(v[4]);
  long t0 = time(0), it = 0;
  long gb = 0;
  int rs = 0;
  while (time(0) - t0 < lim) {
    rs++;
    int d[NM][2];
    for (int q = 0; q < n; q++)
      for (int w = 0; w < 2; w++) d[q][w] = R() % n;
    d[0][0] = 0;
    long cs = ev(n, d, 0).cost, best = cs;
    long since = 0;
    while (since < 200000 && time(0) - t0 < lim) {
      int k = 1 + (R() % 4 == 0);
      int o[2][3];
      for (int i = 0; i < k; i++) {
        int q = R() % n, w = R() % 2;
        if (q == 0 && w == 0) w = 1;
        o[i][0] = q;
        o[i][1] = w;
        o[i][2] = d[q][w];
        d[q][w] = R() % n;
      }
      Res r = ev(n, d, 0);
      it++;
      since++;
      if (r.closed) {
        printf("CLOSED n=%d:", n);
        for (int q = 0; q < n; q++) printf(" %d,%d", d[q][0], d[q][1]);
        printf(" it %ld\n", it);
        return 0;
      }
      double dl = (r.cost - cs) / 1000.0;
      if (dl >= 0 || exp(dl / T1) * 1e9 > R() % 1000000000) {
        cs = r.cost;
        if (cs > best) best = cs, since = 0;
      } else
        for (int i = k - 1; i >= 0; i--) d[o[i][0]][o[i][1]] = o[i][2];
    }
    gb = max(gb, best);
  }
  printf("n %d it %ld restarts %d longest %ld rounds\n", n, it, rs, gb / 1000);
}
