/* One side free: is there a closed set if every spot between two cells remembers the last K crossings of the head and the M known cells next to it?  (tools/oneside/README.md)
 *   g++ -O2 -std=c++17 -o histories histories.cpp
 *   echo "MACHINE R" | histories K M BITS CAP           R: the right side starts blank, the left side is free
 * A crossing is the state of the head and its direction, with BITS = 1 also the value it wrote on the cell it left.  The known side is described at each spot by its next M cells.
 * CLOSED proves that the machine never halts with that side blank and anything on the other.  "halt" may be false: it is only a halt of the coarse description.  CAP: give up after so many cases. */
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint64_t u;
typedef string S;
static u mix(u a, u b, u c) {
  u x = a * 0x9E3779B97F4A7C15ull ^ (b + 0x7F4A7C15) * 0xD6E8FEB86659FD93ull;
  x ^= x >> 29; x = (x ^ c) * 0xBF58476D1CE4E5B9ull; x ^= x >> 32;
  return x * 0x94D049BB133111EBull ^ x >> 7;
}
struct Head { int hl, q, b, hr, s; }; /* the head is on a cell with value b; hl, hr: histories of the spots left and right of it; s: the M cells to the right */
struct Right { int b, hr, s; };
struct Left { int hl, b; };
struct Go { int h, q, s; };
int main(int c, char **v) {
  if (c < 5) return 2;
  int K = atoi(v[1]), M = atoi(v[2]), bits = atoi(v[3]);
  size_t cap = atol(v[4]);
  char m[64], side[4];
  while (scanf("%63s %3s", m, side) == 2) {
    int nx[6][2], wr[6][2], mv[6][2];
    for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
      const char *a = m + 7 * s + 3 * b;
      nx[s][b] = a[0] == '-' ? -1 : a[2] - 'A'; wr[s][b] = a[0] == '1'; mv[s][b] = (a[1] == 'R') == (side[0] == 'R') ? 1 : -1;
    }
    unordered_map<S, int> number{{"", 0}};
    vector<S> name{""};
    auto push = [&](int h, int x) {
      S g = name[h] + char('A' + x);
      if ((int)g.size() > K) g.erase(0, 1);
      auto r = number.insert({g, (int)name.size()});
      if (r.second) name.push_back(g);
      return r.first->second;
    };
    unordered_set<u> seen, sawR, sawL, askR, askL;
    unordered_map<u, vector<Right>> right; /* what can stand right of a spot, by history and next cells */
    unordered_map<int, vector<Left>> left; /* what can stand left of a spot, by history */
    unordered_map<u, vector<Go>> goR;
    unordered_map<int, vector<Go>> goL;
    vector<Head> Q;
    auto add = [&](Head x) { if (seen.insert(mix((u)x.hl << 32 | x.hr, (u)x.s << 8 | (x.q * 2 + x.b), 1)).second) Q.push_back(x); };
    right[0].push_back({0, 0, 0});
    add({0, 0, 0, 0, 0});
    const char *end = "CLOSED";
    for (size_t i = 0; i < Q.size(); i++) {
      if (Q.size() > cap) { end = "gave up"; break; }
      Head x = Q[i];
      if (nx[x.q][x.b] < 0) { end = "halt"; break; }
      int w = wr[x.q][x.b], q = nx[x.q][x.b], extra = bits ? 12 * w : 0;
      if (mv[x.q][x.b] > 0) {
        int h = push(x.hr, q + extra);
        u k = (u)x.hr << M | x.s;
        if (sawL.insert(mix(h, x.hl, w)).second) { left[h].push_back({x.hl, w}); for (auto &g : vector<Go>(goL[h])) add({x.hl, g.q, w, g.h, g.s}); }
        if (askR.insert(mix(k, h, q)).second) { goR[k].push_back({h, q, 0}); for (auto &r : vector<Right>(right[k])) add({h, q, r.b, r.hr, r.s}); }
      } else {
        int h = push(x.hl, q + 6 + extra), s = (x.s << 1 | w) & ((1 << M) - 1);
        u k = (u)h << M | s;
        if (sawR.insert(mix(k, (u)x.hr << 32 | x.s, w)).second) { right[k].push_back({w, x.hr, x.s}); for (auto &g : vector<Go>(goR[k])) add({g.h, g.q, w, x.hr, x.s}); }
        if (x.hl == 0) for (int b = 0; b < 2; b++) add({0, q, b, h, s}); /* a new free cell */
        else if (askL.insert(mix((u)x.hl << 32 | h, q, s)).second) { goL[x.hl].push_back({h, q, s}); for (auto &l : vector<Left>(left[x.hl])) add({l.hl, q, l.b, h, s}); }
      }
    }
    printf("%s %s  %s after %zu cases, %zu histories\n", m, side, end, Q.size(), name.size());
    fflush(stdout);
  }
}
