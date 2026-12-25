// Pieces of B cells that can occur beside the head, on the side away from END: input for endgame.cpp.
//
// usage: pieces MACHINE END(L|R) A B STEPS MAXCONF OUT        g++ -O2 -std=c++17
//
// Closed set of local configurations (state, cell, A cells on the END side, B cells on the other), started from all pieces of the real tape at
// step STEPS. For machines that can halt only on a never-visited cell at END; halts are therefore ignored, and the list is right as long as
// the run has not halted.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef uint64_t u64;

int W[6][2], D[6][2], N[6][2];

struct Side {
  int n;
  u64 mask;
  vector<bool> in;
  vector<vector<u64>> waiting;  // by the n - 1 near cells: configurations that need the far cell
  Side(int n) : n(n), mask((1ull << n) - 1), in(1ull << n), waiting(1ull << (n - 1)) {}
};

int main(int argc, char** argv) {
  if (argc < 8) return 1;
  bool mir = argv[2][0] == 'R';
  int a = atoi(argv[3]), b = atoi(argv[4]);
  long long steps = atof(argv[5]);
  u64 cap = atof(argv[6]), count = 0;
  for (int s = 0; s < 6; s++)
    for (int k = 0; k < 2; k++) {
      const char* p = argv[1] + s * 7 + k * 3;
      if (p[0] == '-') { N[s][k] = -1; continue; }
      W[s][k] = p[0] - '0', D[s][k] = (p[1] == 'R') != mir ? 1 : -1, N[s][k] = p[2] - 'A';
    }
  Side L(a), R(b);
  vector<bool> seen(12ull << (a + b));
  vector<u64> todo;
  auto push = [&](u64 s, u64 x, u64 l, u64 r) {
    u64 i = ((s * 2 + x) << a | l) << b | r;
    if (!seen[i]) seen[i] = true, todo.push_back(i), count++;
  };
  auto addL = [&](u64 g) {
    if (L.in[g]) return;
    L.in[g] = true;
    for (u64 e : L.waiting[g & L.mask >> 1]) push(e >> (b + 1), e >> b & 1, g, e & R.mask);
  };
  auto addR = [&](u64 g) {
    if (R.in[g]) return;
    R.in[g] = true;
    for (u64 e : R.waiting[g & R.mask >> 1]) push(e >> (a + 1), e >> a & 1, e & L.mask, g);
  };
  const long long Z = 1 << 22;
  vector<unsigned char> tape(2 * Z);
  long long h = Z, lo = h, hi = h;
  int q = 0;
  for (long long i = 0; i < steps; i++) {
    int x = tape[h];
    tape[h] = W[q][x], h += D[q][x], q = N[q][x], lo = min(lo, h), hi = max(hi, h);
    if (lo < 99 || hi > 2 * Z - 99) return 1;
  }
  auto left = [&](long long p) { u64 g = 0; for (int i = 0; i < a; i++) g |= (u64)tape[p - i] << i; return g; };
  auto right = [&](long long p) { u64 g = 0; for (int i = 0; i < b; i++) g |= (u64)tape[p + i] << i; return g; };
  for (long long p = h - 1; p >= lo - 2; p--) addL(left(p));
  for (long long p = h + 1; p <= hi + 2; p++) addR(right(p));
  push(q, tape[h], left(h - 1), right(h + 1));
  while (!todo.empty()) {
    u64 i = todo.back();
    todo.pop_back();
    u64 r = i & R.mask, l = i >> b & L.mask, x = i >> (a + b) & 1, s = i >> (a + b + 1);
    if (N[s][x] < 0) continue;
    u64 w = W[s][x], n = N[s][x];
    if (D[s][x] > 0) {
      addL(l);
      u64 l2 = (l << 1 | w) & L.mask, k = r >> 1;
      R.waiting[k].push_back((n << 1 | (r & 1)) << a | l2);
      for (u64 g : {k, k | (u64)1 << (b - 1)}) if (R.in[g]) push(n, r & 1, l2, g);
    } else {
      addR(r);
      u64 r2 = (r << 1 | w) & R.mask, k = l >> 1;
      L.waiting[k].push_back((n << 1 | (l & 1)) << b | r2);
      for (u64 g : {k, k | (u64)1 << (a - 1)}) if (L.in[g]) push(n, l & 1, g, r2);
    }
    if (count > cap) { puts("too many configurations"); return 1; }
  }
  FILE* f = fopen(argv[7], "w");
  u64 pieces = 0;
  for (u64 g = 0; g <= R.mask; g++)
    if (R.in[g]) {
      pieces++;
      for (int i = 0; i < b; i++) fputc('0' + (g >> i & 1), f);
      fputc('\n', f);
    }
  fclose(f);
  printf("%s %s %lu configurations, %lu of %llu pieces\n", argv[1], argv[2], count, pieces, 1ull << b);
}
