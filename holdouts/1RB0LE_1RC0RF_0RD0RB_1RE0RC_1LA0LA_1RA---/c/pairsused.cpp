// How many of the pairs (10)^a does one cycle of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- use up?
// A copy of the symbolic run `srun` of lean/CycleMap.lean on random words P (first cell 1, then n random cells), odd remainders.
// Prints how many cycles end, halt or are still running after 200,000 steps, and a histogram of the pairs used up.
// usage: pairsused CELLS WORDS
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
static const char* T = "1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---";

// 0 halt, 1 next cycle starts, 2 still running
static int run(const string& P, int r, long limit, int& used) {
  vector<char> l, f(1, 1);  // the last cell of each is the one nearest to (under) the head
  for (char c : P + string(r, '0') + "101110") l.push_back(c - '0');
  int a = 0, q = 0;
  used = 0;
  for (long n = 0; n < limit; n++) {
    if (f.empty()) {
      if (q == 3) return 1;
      if (q == 2) {
        a++;
        q = 0;
        f.push_back(1);
        l.push_back(0);
        continue;
      }
      if (--a < -used) used = -a;
      f.push_back(0);
      f.push_back(1);
    }
    const char* t = T + 6 * q + 3 * f.back();
    if (*t == '-') return 0;
    q = t[2] - 'A';
    if (t[1] == 'R') {
      f.pop_back();
      l.push_back(t[0] - '0');
    } else {
      f.back() = t[0] - '0';
      f.push_back(l.empty() ? 0 : l.back());
      if (!l.empty()) l.pop_back();
    }
  }
  return 2;
}

int main(int argc, char** argv) {
  int cells = argc > 1 ? atoi(argv[1]) : 300, words = argc > 2 ? atoi(argv[2]) : 20000;
  mt19937_64 g(5);
  long kind[3] = {0, 0, 0};
  map<int, long> hist;
  for (int i = 0; i < words; i++) {
    string P = "1";
    for (int j = 0; j < cells; j++) P += char('0' + (g() & 1));
    int used, k = run(P, 1 + 2 * (g() & 1), 200000, used);
    kind[k]++;
    if (k == 1) hist[used]++;
  }
  printf("%d words of %d cells: next cycle %ld, halt %ld, still running %ld; pairs used up:", words, cells, kind[1], kind[0], kind[2]);
  for (auto& h : hist) printf(" %d:%ld", h.first, h.second);
  puts("");
}
