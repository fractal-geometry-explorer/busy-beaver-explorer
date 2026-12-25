// One stage of 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC: the tape Q (01)^m with the head in state A just right of it.
//
// Right of the stage's first tape the head only sweeps across, and it always comes back into the last cell but two of the
// first tape in state F (measured over 10^10 steps of the run, see README).  So the left part is run alone, one visit
// after another: enter in F, run until the head leaves.  It leaves in state A, except after a visit that reached the left
// end in state D: then the stage is over (a reset).  A stage can also end in a halt.
//
// usage: g++ -O2 -o stage stage.cpp
//   ./stage M0 M1 VISITS [Q]     one line per m: length, fate, visits, visit of the first new left cell, states on new left cells
//   ./stage depth VISITS         the run's own stage (m = 333): number of visits by deepest cell
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
static const int W[6][2] = {{1, 0}, {1, 1}, {0, 1}, {0, 1}, {9, 1}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {-1, -1}, {1, -1}, {0, -1}, {-1, -1}};
static const int N[6][2] = {{1, 1}, {2, 0}, {4, 3}, {4, 5}, {9, 0}, {3, 2}};
static const int PAD = 400;  // fresh cells kept on the left

struct Stage {
  vector<unsigned char> w;
  int left = PAD;
  long visits = 0, first = 0;
  string record;
  int deepest = 0;
  Stage(const string &q, int m) : w(PAD, 0) {
    for (char c : q) w.push_back(c - '0');
    for (int i = 0; i < m; i++) { w.push_back(0); w.push_back(1); }
    w.resize(w.size() - 2);
  }
  // one visit; 0: goes on, 1: reset, 2: halt, 3: out of fresh cells
  int visit() {
    int len = w.size(), p = len - 1, s = 5;
    deepest = p;
    visits++;
    while (p < len) {
      if (p < deepest) deepest = p;
      if (p < left) {
        left = p;
        record += char('A' + s);
        if (!first) first = visits;
        if (p < 4) return 3;
      }
      int a = w[p];
      if (s == 4 && !a) return 2;
      w[p] = W[s][a];
      p += D[s][a];
      s = N[s][a];
    }
    return s != 0;
  }
};

int main(int argc, char **argv) {
  string q = "110111110101010101110101111101111101010111010101011111010101110101010111011111011111";
  if (argc > 2 && string(argv[1]) == "depth") {
    Stage st(q, 333);
    long most = atol(argv[2]);
    vector<long> count(st.w.size());
    int r = 0;
    while (!r && st.visits < most) { r = st.visit(); count[st.deepest]++; }
    printf("%ld visits, end code %d; cells from the left end: visits\n", st.visits, r);
    for (size_t i = 0; i < count.size(); i++)
      if (count[i]) printf("%ld:%ld ", (long)i - PAD, count[i]);
    puts("");
    return 0;
  }
  if (argc < 4) return 1;
  if (argc > 4) q = argv[4];
  const char *fate[] = {"open", "reset", "HALT", "full"};
  for (int m = atoi(argv[1]); m <= atoi(argv[2]); m++) {
    Stage st(q, m);
    int r = 0;
    while (!r && st.visits < atol(argv[3])) r = st.visit();
    printf("m %d length %zu %s visits %ld first %ld %s\n", m, q.size() + 2 * m, fate[r], st.visits, st.first, st.record.c_str());
  }
}
