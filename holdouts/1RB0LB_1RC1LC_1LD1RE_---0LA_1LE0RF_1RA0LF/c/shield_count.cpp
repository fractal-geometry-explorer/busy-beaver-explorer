// A count that does not use the closed set of lean/Shield.lean, only the words written in it: along the run from blank tape, every situation
// with the head at most B cells from the left end of the written tape and no regular block in between is looked up among the listed turns.
//     python3 ../py/shield_words.py MACHINE DIR && g++ -O2 -o shield_count shield_count.cpp
//     ./shield_count MACHINE B STEPS START DIR/turns.txt DIR/blocks.txt        (B: the bound in ShieldProof.lean)
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

const long SIZE = 1L << 25;
static unsigned char t[SIZE];

int main(int argc, char **argv) {
  string table;
  for (char *q = argv[1]; *q; q++)
    if (*q != '_') table += *q;
  int bound = atoi(argv[2]);
  long steps = atof(argv[3]), start = atof(argv[4]);
  unordered_map<string, vector<string>> turns;  // state, cell and left word; the words on the right
  vector<string> blocks;
  ifstream turnFile(argv[5]), blockFile(argv[6]);
  for (string a, near, far; turnFile >> a >> near >> far;) turns[a + (near == "-" ? "" : near)].push_back(far);
  for (string b; blockFile >> b;) blocks.push_back(b);

  auto listed = [&](const string &key, long p) {
    auto it = turns.find(key);
    if (it == turns.end()) return false;
    for (auto &far : it->second) {
      size_t i = 0;
      while (i < far.size() && t[p + 1 + i] == far[i] - '0') i++;
      if (i == far.size()) return true;
    }
    return false;
  };

  long p = SIZE / 2, lo = p, count = 0, bad = 0;
  int s = 0;
  for (long k = 0; k < steps; k++) {
    if (k >= start && p - lo <= bound) {
      long l = lo;
      while (!t[l] && l < p) l++;
      string key = {char('A' + s), char('0' + t[p])};
      for (long i = p - 1; i >= l; i--) key += char('0' + t[i]);
      bool block = false;
      for (auto &b : blocks) block = block || key.find(b, 2) != string::npos;
      if (!block) {
        count++;
        if (!listed(key, p) && !bad++) printf("first unlisted: step %ld %s\n", k, key.c_str());
      }
    }
    const char *e = &table[s * 6 + t[p] * 3];
    if (*e == '-') return printf("halt at step %ld\n", k), 0;
    t[p] = *e - '0';
    p += e[1] == 'R' ? 1 : -1;
    s = e[2] - 'A';
    if (p < lo) lo = p;
    if (p < 200 || p > SIZE - 200) return puts("tape too short"), 1;
  }
  printf("%ld situations near the end without a block, %ld of them not listed\n", count, bad);
}
