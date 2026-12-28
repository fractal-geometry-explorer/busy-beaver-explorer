// Can a tape halt after the head has passed every cell many times?  Random tapes of L cells, random head position and state, blank outside.
// At a halt: the least number of earlier visits to a cell of the original tape.
//   g++ -O2 -march=native -o worked_over worked_over.cpp && ./worked_over L COUNT SEED STEPS
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <vector>
using namespace std;
const char *M = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";

int main(int, char **v) {
  int W[6][2], D[6][2], Q[6][2];
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *p = M + 7 * s + 3 * b;
    W[s][b] = p[0] == '1'; D[s][b] = p[1] == 'R' ? 1 : -1; Q[s][b] = p[2] == '-' ? -1 : p[2] - 'A';
  }
  const int L = atoi(v[1]), O = 1 << 19;
  mt19937_64 g(atol(v[3]));
  vector<unsigned char> t(1 << 20);
  vector<int> seen(1 << 20);
  map<int, int> least;
  long halts = 0;
  int best = -1;
  for (int k = 0; k < atoi(v[2]); k++) {
    int x = O + g() % L, s = g() % 6, lo = O, hi = O + L;
    for (int i = 0; i < L; i++) t[O + i] = g() & 1;
    bool halt = false;
    long i = 0;
    for (; i < atof(v[4]) && !halt; i++) {
      const int b = t[x];
      if (Q[s][b] < 0) { halt = true; break; }
      seen[x]++; t[x] = W[s][b]; x += D[s][b]; s = Q[s][b];
      lo = min(lo, x); hi = max(hi, x);
    }
    if (halt) {
      const int m = *min_element(seen.begin() + O, seen.begin() + O + L);
      halts++; least[m]++;
      if (m > best) { best = m; printf("halt at step %ld, every cell visited at least %d times before\n", i, m); }
    }
    fill(t.begin() + lo - 1, t.begin() + hi + 2, 0);
    fill(seen.begin() + lo - 1, seen.begin() + hi + 2, 0);
  }
  printf("%ld halts; least number of visits: how often\n", halts);
  for (auto &p : least) printf("%d: %d\n", p.first, p.second);
}
