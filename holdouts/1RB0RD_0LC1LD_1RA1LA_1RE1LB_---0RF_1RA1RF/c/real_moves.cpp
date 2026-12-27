// The local moves that the run from blank tape really makes, for py/real_prices.py.
//   g++ -O2 -march=native -o real_moves c/real_moves.cpp && ./real_moves 9 1e9 moves.txt [parity]
// Plain simulation, cell by cell.  From step 10^6 on, the tape is cut into a left part, the head, a right part and the long block at the
// right end with the tail behind it.  Each step outside the block is recorded once as: state, last direction, symbol, the K cells to the
// left, the up to K cells between head and block, parity of the block, tail; with `parity` also the parities of the number of 1s and of the
// number of places where a 0 follows a 1, on both sides.  Each trip into the block is recorded by the situation in which it starts.
#include <cstdio>
#include <cstdlib>
#include <map>
#include <array>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
typedef unsigned long long u;
const int W[6][2] = {{1,0},{0,1},{1,1},{1,1},{0,0},{1,1}}, D[6][2] = {{1,1},{-1,-1},{1,-1},{1,-1},{0,1},{1,1}},
          Q[6][2] = {{1,3},{2,3},{0,0},{4,1},{0,5},{0,5}};

int main(int argc, char **argv) {
  const int K = atoi(argv[1]);
  const u total = strtod(argv[2], 0), M = (1ull << K) - 1;
  FILE *f = fopen(argv[3], "w");
  const bool parity = argc > 4;
  vector<unsigned char> t(1 << 22);
  long h = 1 << 20, hi = h, lo = h;
  int q = 0, dir = 0;
  u i = 0, lastnew = 0;
  auto step = [&]() {
    int a = t[h];
    if (q == 4 && !a) { puts("HALT"); exit(1); }
    t[h] = W[q][a]; dir = D[q][a]; h += dir; q = Q[q][a]; i++;
    if (h > hi) hi = h;
    if (h < lo) lo = h;
    return a;
  };
  while (i < 1000000 || h > hi - 3000) step();

  long s = hi, e;                                     // the block is t[s..e-1]
  for (;;) {
    while (!t[s]) s--;
    e = s + 1;
    while (t[s - 1]) s--;
    if (e - s >= 25) break;
    s--;
  }
  vector<string> tails;
  auto bottom = [&]() {                               // number of (tail, parity of the block)
    long end = hi + 1;
    while (!t[end]) end--;
    string z;
    for (long x = e; x <= end; x++) z += char('0' + t[x]);
    size_t k = 0;
    while (k < tails.size() && tails[k] != z) k++;
    if (k == tails.size()) tails.push_back(z);
    return (int)(2 * k + (e - s) % 2);
  };
  int bot = bottom(), gl = 0, gr = 0;
  u A = 0, B = 0;                                     // K cells left of the head, K cells right of it before s; bit 0 is the nearest
  auto toggle = [](int c, int nearer) { return c ? 1 : nearer ? 2 : 0; };
  auto reload = [&]() {
    A = B = 0; gl = gr = 0;
    for (long x = lo - 1; x < h; x++) { A = (A << 1 | t[x]) & M; gl ^= toggle(t[x], t[x - 1]); }
    for (long x = s - 1; x > h; x--) { gr ^= toggle(t[x], B & 1); B = (B << 1 | t[x]) & M; }
  };
  reload();
  unordered_set<u> seen;
  map<array<u, 3>, int> visits;
  dir = 0;
  while (i < total || h >= s) {
    if (h >= s) {
      if (visits.emplace(array<u, 3>{(u)q, A | (parity ? (u)gl << K : 0), (u)bot}, 1).second) lastnew = i;
      const long s0 = s, mid = (s + e) / 2;
      while (h >= s0) step();
      for (s = mid; s > s0 && t[s - 1];) s--;
      for (e = mid; t[e];) e++;
      bot = bottom();
      const int a = t[h];
      A >>= 1;
      if (t[h - K]) A |= 1ull << (K - 1);
      gl ^= toggle(a, A & 1);
      B = 0; gr = 0;
      for (long x = s - 1; x > h; x--) { gr ^= toggle(t[x], B & 1); B = (B << 1 | t[x]) & M; }
      continue;
    }
    const long room = s - 1 - h;
    const int a = t[h], tags = parity ? gr << 2 | gl : 0;
    if (dir) {
      u key = ((((((u)(bot << 4 | tags) << 5 | (room < K ? room : K)) << K | B) << K | A) << 1 | a) << 1 | (dir > 0)) * 6 + q;
      if (seen.insert(key).second) lastnew = i;
    }
    const int w = W[q][a];
    if (D[q][a] > 0) {
      gl ^= toggle(w, A & 1);
      A = (A << 1 | w) & M;
      B >>= 1;
      if (h + 1 + K < s && t[h + 1 + K]) B |= 1ull << (K - 1);
      if (h + 1 < s) gr ^= toggle(t[h + 1], B & 1);
    } else {
      gr ^= toggle(w, B & 1);
      B = (B << 1 | w) & M;
      A >>= 1;
      if (t[h - 1 - K]) A |= 1ull << (K - 1);
      gl ^= toggle(t[h - 1], A & 1);
    }
    step();
  }
  const u A1 = A, B1 = B; const int gl1 = gl, gr1 = gr;
  reload();
  if (A != A1 || B != B1 || gl != gl1 || gr != gr1) { puts("BOOKKEEPING ERROR"); return 1; }
  printf("K %d: %zu moves and %zu kinds of trip into the block in %llu steps, the last new one at step %llu; block %ld, left of it %ld\n",
         K, seen.size(), visits.size(), i, lastnew, e - s, s - lo);
  fprintf(f, "K %d\n", K);
  for (auto &z : tails) fprintf(f, "T %s\n", z.c_str());
  for (u k : seen) fprintf(f, "M %llu\n", k);
  for (auto &x : visits) fprintf(f, "W %llu %llu %llu\n", x.first[0], x.first[1], x.first[2]);
}
