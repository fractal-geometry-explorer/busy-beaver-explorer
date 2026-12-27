// 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA from blank tape: what the right end looks like at each visit to a fresh right cell.
// The tape there ends in (11100)-periodic cells and 110 with the head on the last cell. L = cells from the left end of the
// periodic part (its fifth cell) to the head; the shape is the six cells around that place.
//   g++ -O2 -o right_end right_end.cpp && ./right_end STEPS      (3e9 steps: about 20 seconds)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
using namespace std;
static const char *TM = "1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA";
static char t[1 << 26];

int main(int argc, char **argv) {
  long steps = atof(argv[1]);
  int W[12], D[12], X[12];
  for (int k = 0; k < 12; k++) {
    const char *q = TM + (k / 2) * 7 + (k % 2) * 3;
    X[k] = *q == '-' ? -1 : q[2] - 'A';
    W[k] = q[0] - '0';
    D[k] = q[1] == 'R' ? 1 : -1;
  }
  int p = 1 << 25, lo = p, hi = p, s = 0, n = 0, length = 0, record = 0, fall = 0;
  string shape;
  map<string, pair<int, int>> moves; // count, first visit
  for (long i = 0; i < steps; i++) {
    int k = 2 * s + t[p];
    if (X[k] < 0) { printf("HALT after %ld steps\n", i); return 0; }
    t[p] = W[k]; p += D[k]; s = X[k];
    lo = min(lo, p);
    if (p <= hi) continue;
    hi = p; n++;
    int j = hi - 3;
    while (j - 5 >= lo && t[j] == t[j - 5]) j--;
    string now;
    for (int z = j - 4; z < j + 2; z++) now += char('0' + t[z]);
    int l = hi - j;
    if (n > 40) {
      auto &m = moves[shape + " -> " + now + (l >= length ? "  L +" : "  L ") + to_string(l - length)];
      if (!m.first++) m.second = n;
    }
    shape = now; length = l; record = max(record, l); fall = max(fall, record - l);
    if ((n & (n - 1)) == 0 && n >= 64) printf("visit %d, step %ld: L %d, left part %d cells\n", n, i + 1, l, j - 4 - lo);
  }
  printf("%d visits; L never fell more than %d below its record. Moves from visit 41 on:\n", n, fall);
  for (auto &m : moves) printf("%8d  %s   first at visit %d\n", m.second.first, m.first.c_str(), m.second.second);
}
