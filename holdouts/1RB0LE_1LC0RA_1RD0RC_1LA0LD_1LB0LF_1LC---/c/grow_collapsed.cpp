// Like grow.cpp, but the memory forgets repeats.  Read a tape from its left end.  Whenever the cells read so far end in C + 1 copies of a
// word of at most P cells, one copy is dropped; of what is left the last K cells are kept.  Is there a closed set of tapes given by what may
// follow each such memory, that contains the real tapes and never halts?  The set starts from the visits in the first 3 * 10^7 steps
// (state B at a fresh left end, tape 0100..).  Random tapes from the set are run for 10^5 steps, and what their visits show is added.
// Every addition is forced, so one tape that halts rules out all sets for this K, C, P.
//   g++ -O2 -march=native -o grow_collapsed grow_collapsed.cpp && ./grow_collapsed K C P SECONDS SEED      (halting tapes are printed)
// With a sixth argument P0 only words of at least P0 cells are cut; P0 = P = 6 counts repeats of 1, 2, 3 and 6 cells in steps of 6 cells.
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
const char *M = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
int W[6][2], D[6][2], Q[6][2], K, C, P, P0 = 1;
vector<string> name;                                // the memories
unordered_map<string, int> number;
vector<array<int, 2>> after;
vector<unsigned char> allowed;                      // bit 0, 1: that cell may follow; bit 2: the tape may end
long moves = 0;

int memory(const string &s) {
  auto r = number.emplace(s, name.size());
  if (r.second) { name.push_back(s); after.push_back({-1, -1}); allowed.push_back(0); }
  return r.first->second;
}
int next_memory(int a, int cell) {
  if (after[a][cell] >= 0) return after[a][cell];
  string s = name[a] + char('0' + cell);
  for (bool again = true; again;) {
    again = false;
    const int n = s.size();
    for (int p = P0; p <= P && p * (C + 1) <= n && !again; p++) {
      again = true;
      for (int i = n - 1; i >= n - p * C && again; i--) again = s[i] == s[i - p];
      if (again) s.erase(n - p);
    }
  }
  if ((int)s.size() > K) s = s.substr(s.size() - K);
  const int r = memory(s);
  return after[a][cell] = r;
}
void allow(int a, int bit) { if (!(allowed[a] >> bit & 1)) { allowed[a] |= 1 << bit; moves++; } }

vector<unsigned char> t(1 << 21);
const int O = 1 << 20;
// runs the tape written at O.. from state s at O, adds its visits; steps until the halt, or -1
long run(int s, int len, long steps) {
  int x = O, lo = O, hi = O + len;
  long i = 0, res = -1;
  for (; i < steps; i++) {
    int b = t[x];
    if (Q[s][b] < 0) { res = i; break; }
    t[x] = W[s][b]; x += D[s][b]; s = Q[s][b];
    if (x > hi) hi = x;
    if (x < lo) {
      lo = x;
      if (s == 1 && t[lo + 1] && !t[lo + 2] && !t[lo + 3]) {
        int end = hi, a = 0;
        while (!t[end]) end--;
        for (int y = lo + 1; y <= end; y++) { allow(a, t[y]); a = next_memory(a, t[y]); }
        allow(a, 2);
      }
    }
  }
  fill(t.begin() + lo - 1, t.begin() + hi + 2, 0);
  return res;
}

int main(int c, char **v) {
  K = atoi(v[1]); C = atoi(v[2]); P = atoi(v[3]);
  if (c > 6) P0 = atoi(v[6]);
  mt19937_64 g(atol(v[5]));
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *p = M + 7 * s + 3 * b;
    W[s][b] = p[0] == '1'; D[s][b] = p[1] == 'R' ? 1 : -1; Q[s][b] = p[2] == '-' ? -1 : p[2] - 'A';
  }
  memory("");
  run(0, 0, 30000000);
  const long seed = moves;
  long tapes = 0, halts = 0, late = 0;
  const auto t0 = chrono::steady_clock::now();
  while (halts < 30 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() < atof(v[4])) {
    string w = "0";
    int a = 0;
    const size_t aim = 60 + g() % 900;
    bool done = false;
    while (w.size() < 3000 && !done) {
      const int m = allowed[a], cells = m & 3;
      if (m & 4 && (w.size() > aim || !cells)) { done = true; break; }
      const int b = cells == 3 ? g() % 2 : cells == 2;
      w += char('0' + b);
      a = next_memory(a, b);
    }
    if (!done) continue;
    const long before = moves;
    for (size_t i = 0; i < w.size(); i++) t[O + i] = w[i] - '0';
    const long r = run(1, w.size(), 100000);
    tapes++;
    if (moves > before) late = tapes;
    if (r >= 0 && ++halts <= 2) printf("halt after %ld steps: %s\n", r, w.c_str());
  }
  printf("K %d C %d P %d: %ld allowed moves from the real tapes, %ld at the end, %zu memories; %ld random tapes, %ld halt, last new move at tape %ld\n",
         K, C, P, seed, moves, name.size(), tapes, halts, late);
}
