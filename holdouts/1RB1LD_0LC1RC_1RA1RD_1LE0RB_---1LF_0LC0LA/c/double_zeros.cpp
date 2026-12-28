// Double zeros on the left half, away from the left end of the tape (README, "What a halt away from the left end needs").
//
//   ./double_zeros SEED SECONDS BLOCKS SIZES
//
// One visit with the short rules (short_rules.cpp) from random lists: 1..BLOCKS odd blocks of 5, 7, .. (SIZES values)
// and an even last block of 2..12.  Counted are the anchors `0 1111 [0>`, which write `0 010` and so a double zero, with
// ones further left (so not at the left end), by
//   - the next runs to the right after the step (at most three, `$` = last run, the numbers from 21 on as 21),
//   - "one step down": the zero in front of 1111 is that of `0010 (110)^j` for j = 0, 1, 2, an older double zero.
// Lists that halt are listed once with a count.
//
//   g++ -O2 -march=native -o double_zeros double_zeros.cpp
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;

static map<string, long> after, halted;
static long down[3];

static void doubleZero(const string& x, const vector<int>& runs) {  // x ends in 0 1111, runs already updated
  size_t end = x.size() - 4, first = x.find('1');
  if (first + 5 >= end) return;
  string k;
  for (size_t i = runs.size(), n = 0; i-- && n < 3; n++) k += to_string(min(runs[i], i ? 21 : 20)) + (i ? " " : "$");
  after[k]++;
  size_t p = end;
  for (int j = 0; j < 3 && p >= 4; j++, p -= 3) {
    if (!x.compare(p - 4, 4, "0010") && first < p - 4) down[j]++;
    if (x.compare(p - 3, 3, "110")) break;
  }
}

// One rule; true if the machine halts instead.
static bool rule(string& x, vector<int>& runs, bool& sweep) {
  if (!sweep) {
    size_t n = x.size();
    if (n < 12) x = string(16, '0') + x, n += 16;
    if (x[n - 1] == '0') return true;
    runs.back() += 2;
    if (x[n - 2] == '1' && x[n - 3] == '0') x.resize(n - 3), x += '1';
    else if (x[n - 2] == '1' && x[n - 4] == '0') x.resize(n - 4), runs.push_back(1);
    else if (x[n - 2] == '1') {
      if (x[n - 5] == '0') doubleZero(x, runs);
      x.resize(n - 4), x += "010", sweep = true;
    } else if (x[n - 3] == '1') x.resize(n - 2);
    else x.resize(n - 3), x += "11", sweep = true;
    return false;
  }
  int m = runs.back();
  runs.pop_back();
  bool last = runs.empty();
  for (int i = m % 3 ? 0 : 1; i < m / 3; i++) x += "110";
  x += m % 3 == 0 ? "1111" : m % 3 == 2 ? "11" : last ? "111" : "10";
  if (last) runs.push_back(0);
  sweep = !last && m % 3 != 2;
  return false;
}

int main(int argc, char** argv) {
  if (argc < 5) return puts("usage: double_zeros SEED SECONDS BLOCKS SIZES"), 1;
  mt19937_64 g(atoi(argv[1]));
  int blocks = atoi(argv[3]), sizes = atoi(argv[4]);
  long lists = 0;
  for (time_t t0 = time(0); time(0) - t0 < atoi(argv[2]);) {
    vector<int> runs{2 + 2 * int(g() % 6)};
    for (int i = 1 + g() % blocks; i--;) runs.push_back(5 + 2 * int(g() % sizes));
    vector<int> list = runs;
    string x = string(16, '0') + "11";
    bool sweep = true;
    lists++;
    for (;;) {
      if (rule(x, runs, sweep)) {
        string k;
        for (size_t i = list.size(); i--;) k += " " + to_string(list[i]);
        halted[k]++;
        break;
      }
      size_t i = x.find('1');
      if (sweep && runs.back() >= 5 && i + 2 == x.size() && x[i + 1] == '1') break;
    }
  }
  printf("%ld lists\n", lists);
  for (auto& h : halted) printf("halts:%s (%ld times)\n", h.first.c_str(), h.second);
  printf("steps down onto 0010 (110)^j: j=0 %ld, j=1 %ld, j=2 %ld\n", down[0], down[1], down[2]);
  for (auto& a : after) printf("%12ld  %s\n", a.second, a.first.c_str());
}
