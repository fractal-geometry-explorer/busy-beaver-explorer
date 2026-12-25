// 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA: how much of the ordered left end can a random tape behind it destroy?
// Takes the first D cells at the left end of the real run (after round 200), puts 60,000 random cells behind them (blocks
// 1, 10, 100) and follows 60 rounds. After each round it measures how many cells at the end still agree with the end of the
// real run at some round after 1,000 (up to 1,200 cells), and counts the different words seen in the first cells.
//   g++ -O2 -std=c++17 tail_loss.cpp -o tail_loss && ./tail_loss 400 40 1     (D, seconds of trials, seed)
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;

const char* TABLE = "1RB0LB1RC1LE1LD0RF---1LB0LA0LC1LB1RA";
const long SIZE = 1 << 25, FAR = 60000;
const int DEPTH = 1200, ROUNDS = 60, KEEP = 2000;
static unsigned char t[SIZE];

struct Head {
  long p;
  int s;
  bool step() {  // false: halt
    const char* e = TABLE + s * 6 + t[p] * 3;
    if (*e == '-') return false;
    t[p] = *e - '0';
    p += e[1] == 'R' ? 1 : -1;
    s = e[2] - 'A';
    return true;
  }
};
struct Round {  // a round ends at a new leftmost cell after a trip of more than 60 cells
  long lo;
  bool away = false;
  bool ends(long p) {
    if (p > lo + 60) away = true;
    if (p >= lo) return false;
    lo = p;
    bool r = away;
    away = false;
    return r;
  }
};
struct Trie {
  vector<array<int, 2>> n{{0, 0}};
  void add(const unsigned char* p) {
    int c = 0;
    for (int i = 0; i < DEPTH; i++) {
      if (!n[c][p[i]]) {
        n[c][p[i]] = n.size();
        n.push_back({0, 0});
      }
      c = n[c][p[i]];
    }
  }
  int agree(const unsigned char* p) const {
    int c = 0, i = 0;
    for (; i < DEPTH; i++)
      if (!(c = n[c][p[i]])) break;
    return i;
  }
};

int main(int argc, char** argv) {
  if (argc < 4) return 1;
  const int D = atoi(argv[1]);
  mt19937_64 rng(atoi(argv[3]));
  Trie real;
  vector<pair<vector<unsigned char>, int>> starts;
  {
    Head h{SIZE / 2, 0};
    Round r{h.p};
    for (long n = 0, k = 0; n < 1200000000; n++) {
      h.step();
      if (!r.ends(h.p) || ++k <= 200) continue;
      if (k > 1000) real.add(t + h.p);
      if (k % 7 == 0 || k % 7 == 3) starts.push_back({vector<unsigned char>(t + h.p, t + h.p + KEEP), h.s});
    }
  }
  const long O = SIZE / 2;
  memset(t, 0, sizeof t);
  map<int, long> least;
  const int len[4] = {32, 48, 64, 96};
  set<string> words[4];
  long tries = 0, halts = 0;
  for (clock_t c0 = clock(); double(clock() - c0) / CLOCKS_PER_SEC < atof(argv[2]); tries++) {
    const auto& a = starts[rng() % starts.size()];
    memset(t + O - 2000, 0, 2000);
    memcpy(t + O, a.first.data(), D);
    for (long i = D; i < FAR;) {
      int x = rng() % 3;  // 1, 10 or 100
      t[O + i++] = 1;
      for (; x > 0 && i < FAR; x--) t[O + i++] = 0;
    }
    Head h{O, a.second};
    Round r{O};
    int low = D;
    for (int g = 0; g < ROUNDS;) {
      if (!h.step()) {
        halts++;
        break;
      }
      if (h.p >= O + FAR) return puts("random part too short"), 1;
      if (!r.ends(h.p)) continue;
      g++;
      low = min(low, real.agree(t + h.p));
      for (int q = 0; q < 4; q++) words[q].insert(string((char*)t + h.p, len[q]));
    }
    least[low / 20 * 20]++;
  }
  printf("D=%d tries %ld halts %ld\n least agreement:", D, tries, halts);
  for (auto& x : least) printf(" %d:%ld", x.first, x.second);
  printf("\n different words in the first 32, 48, 64, 96 cells: %zu %zu %zu %zu\n", words[0].size(), words[1].size(),
         words[2].size(), words[3].size());
}
