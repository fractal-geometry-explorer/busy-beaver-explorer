// 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC as a list of whole numbers.
// The tape at a fresh leftmost cell (state A) is read as runs in which neighbouring cells differ, split
// between two equal cells. A run of 4u-1 cells is printed as u; any other run as its length with a dot
// (30.), and a run that ends on a 0 as its length with a prime (30'). A round starts when the first run is a single 1.
//   g++ -O2 -o rounds rounds.cpp
//   ./rounds blank STEPS        the list at every round start of the run from blank tape
//   ./rounds lists < lists.txt  each input line "a b c ..." is the tape 1; a, b, c, ...; one round is run
#include <cstdio>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
static const char *TM = "1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC";
static const int N = 1 << 24;
static char t[N];
static int W[12], D[12], X[12];

// The list behind the single 1 that starts at cell p, or false if the first run is not a single 1.
static bool read_list(int p, int hi, string &out) {
  while (!t[hi]) hi--;
  if (p < hi && t[p] != t[p + 1]) return false;
  out.clear();
  int len = 1;
  for (int j = p + 1; j <= hi; j++) {
    if (j < hi && t[j] != t[j + 1]) { len++; continue; }
    if (j < hi && !t[j]) out += to_string(len) + "' ";
    else if (len % 4 == 3) out += to_string((len + 1) / 4) + " ";
    else out += to_string(len) + ". ";
    len = 1;
  }
  return true;
}

// Runs from state A at cell p. Prints at round starts; stops after one of them if once is set.
static void run(int p, int hi, long long steps, bool once) {
  int s = 0, lo = p;
  string l;
  for (long long i = 0; i < steps; i++) {
    int k = 2 * s + t[p];
    if (X[k] < 0) { printf("HALT\n"); return; }
    t[p] = W[k]; p += D[k]; s = X[k];
    if (p > hi) hi = p;
    if (p < 2 || p > N - 3) { printf("TAPE FULL\n"); return; }
    if (p < lo) {
      lo = p;
      if (s == 0 && read_list(p + 1, hi, l)) { printf("%s\n", l.c_str()); if (once) return; }
    }
  }
  if (once) printf("NO ROUND\n");
}

int main(int argc, char **argv) {
  for (int k = 0; k < 12; k++) {
    const char *q = TM + (k / 2) * 7 + (k % 2) * 3;
    if (*q == '-') { X[k] = -1; continue; }
    W[k] = q[0] - '0'; D[k] = q[1] == 'R' ? 1 : -1; X[k] = q[2] - 'A';
  }
  if (argc > 2 && !strcmp(argv[1], "blank")) { run(N / 2, N / 2, atoll(argv[2]), false); return 0; }
  string line;
  while (getline(cin, line)) {
    stringstream ss(line);
    vector<int> runs = {1};
    for (int u; ss >> u;) runs.push_back(4 * u - 1);
    memset(t + N / 2 - (1 << 16), 0, 1 << 17);
    int q = N / 2;
    for (int r : runs) for (int i = 0; i < r; i++) t[q++] = i % 2 == 0;
    run(N / 2 - 1, q, 4000000000LL, true);
  }
}
