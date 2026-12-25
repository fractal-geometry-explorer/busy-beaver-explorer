// Where do runs go that leave the cycle of lean/Cycle.lean?  Samples, not a proof.
//
//   g++ -O3 -o fallback fallback.cpp
//   python3 ../py/endcycle.py list > settled.txt
//   ./fallback settled.txt LEVEL P SECONDS SEED
//
// LEVEL = 0: start from first block 1^9, empty list, tail 1, a random gap and random frames.
// LEVEL > 0 (use 80 or 90): start in the bulk with the LEVEL leftmost numbers of `settled` still on the list, the tail that
// the next number gives, and random gap and frames: a run that comes down to the left end after a long trip, with free data.
//   The two stack rules bring it to the left end.  If the word there starts with the first 16 frames of `endWord`, it is
//   in the cycle and the sample is dropped; the others have left the cycle.
// Every number is random with P(k) = (1 - P/100) (P/100)^k; frames further right are drawn when the head gets there.
// The run then goes cell by cell until it has shown the end word up to its 16th frame twice (it is back in the cycle and
// one whole long trip has gone well), until it halts, or for 3*10^6 steps.
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <vector>
using namespace std;

static const char *MACHINE = "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC";
static const int END_WORD[16][2] = {{3, 0}, {0, 3}, {0, 1}, {0, 1}, {1, 3}, {5, 2}, {0, 1}, {0, 0},
                                    {0, 1}, {4, 2}, {4, 3}, {0, 0}, {0, 0}, {0, 0}, {0, 0}, {0, 1}};
static const int START = 1 << 17, ROOM = 1 << 18, LEFT = 8000;
static unsigned char tape[ROOM];

static uint64_t state;
static uint64_t rnd() {
  state ^= state << 13; state ^= state >> 7; state ^= state << 17;
  return state * 2685821657736338717ULL;
}

struct Frame { int j, r; };

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: fallback settled.txt LEVEL P SECONDS SEED\n"); return 2; }
  vector<int> settled;
  { ifstream f(argv[1]); int a; while (f >> a) settled.push_back(a); }
  const int level = atoi(argv[2]), p = atoi(argv[3]);
  const double seconds = atof(argv[4]);
  state = 88172645463325252ULL * (2 * atoi(argv[5]) + 1);
  if (settled.size() != 265 || level < 0 || level > 263 || p < 1 || p > 95) { fprintf(stderr, "bad arguments\n"); return 2; }

  int next[12];  // write | right << 1 | state << 2, or -1
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char *q = MACHINE + 7 * s + 3 * b;
      next[2 * s + b] = q[0] == '-' ? -1 : (q[0] - '0') | (q[1] == 'R') << 1 | (q[2] - 'A') << 2;
    }
  vector<unsigned char> lock(9, 1);  // the end word: 1^9 0 1^4 0^20 and its first 16 frames; the head stands on the first of the 20 blanks
  auto add = [&](int bit, int n) { lock.insert(lock.end(), n, bit); };
  add(0, 1); add(1, 4); add(0, 20);
  for (auto &f : END_WORD) { add(1, 3 * f[0] + 4); add(0, 3 * f[1] + 2); }
  vector<int> drawn;
  auto draw = [&] { int k = 0; while ((int)(rnd() % 100) < p) k++; drawn.push_back(k); return k; };

  long samples = 0, dropped = 0, in_cycle = 0, back = 0, halted = 0, stopped = 0, lone = 0;
  int used = ROOM - START;
  auto t0 = chrono::steady_clock::now();
  while ((samples & 63) || chrono::duration<double>(chrono::steady_clock::now() - t0).count() < seconds) {
    samples++; drawn.clear();
    vector<int> S(settled.begin(), settled.begin() + level);
    vector<Frame> fr;  // top last
    int t = 1, r = draw();
    if (level) {
      t = settled[level] + 1; r = settled[level + 1] + 2 + 2 * r;
      bool ok = true;
      for (long n = 0; r == 0 || S.size() >= 2; n++) {
        if (n > 40000 || S.size() > 1200) { ok = false; break; }
        if (r == 0) {
          Frame f;
          if (fr.empty()) { f.j = draw(); f.r = draw(); } else { f = fr.back(); fr.pop_back(); }
          S.push_back(t + 1); S.insert(S.end(), f.j, 0); t = 0; r = f.r;
        } else {
          int m = S.back(); S.pop_back();
          int x = S.back(); S.pop_back();
          fr.push_back({t, r - 1}); t = x + 1; r = m;
        }
      }
      if (!ok) { dropped++; continue; }
      bool same = S.empty() && t == 1 && r == 6 && fr.size() >= 16;
      for (int i = 0; same && i < 16; i++)
        same = fr[fr.size() - 1 - i].j == END_WORD[i][0] && fr[fr.size() - 1 - i].r == END_WORD[i][1];
      if (same) { in_cycle++; continue; }
    }
    memset(tape + START - LEFT, 0, LEFT + used);
    int end = START;
    auto put = [&](int bit, int n) { memset(tape + end, bit, n); end += n; };
    auto frame = [&](Frame f) { put(1, 3 * f.j + 4); put(0, 3 * f.r + 2); };
    put(1, 9); put(0, 1);
    for (int k : S) { put(1, 3 * k + 2); put(0, 1); }
    put(1, 3 * t + 1);
    int h = end, s = 3, lo = START, result = 0;
    long seen = 0, n = 0;
    bool found = false;  // a 1 between blanks (two on its left) right of the block next to the left end, at a visit
    put(0, 3 * r + 2);
    while (!fr.empty()) { frame(fr.back()); fr.pop_back(); }
    for (; n < 3000000; n++) {
      if (h >= end - 4) { int j = draw(); frame({j, draw()}); }
      if (end > ROOM - 2000 || lo < START - LEFT + 10) break;
      int e = next[2 * s + tape[h]];
      if (e < 0) { result = 2; break; }
      tape[h] = e & 1; h += (e & 2) - 1; s = e >> 2;
      if (h < lo) {
        lo = h;
        if (!found && s == 0 && !tape[h + 2])
          for (int i = h + 12; i < end - 1; i++)
            if (tape[i] && !tape[i - 1] && !tape[i + 1] && !tape[i - 2]) { found = true; lone++; break; }
      }
      if (s == 3 && tape[h] == 0 && h >= 14 && !memcmp(tape + h - 14, lock.data(), lock.size()) && !tape[h - 15]) {
        if (seen && n - seen > 3000) { result = 1; break; }
        seen = n;
      }
    }
    used = end - START + 10;
    if (result == 1) back++;
    else if (result == 0) stopped++;
    else if (++halted <= 20) {
      printf("halt after %ld steps, drawn:", n);
      for (int k : drawn) printf(" %d", k);
      puts(""); fflush(stdout);
    }
  }
  printf("level %d p %d: %ld samples, %ld dropped, %ld in the cycle, %ld left it: %ld back, %ld halted, %ld stopped at the limits; %ld with a lone 1\n",
         level, p, samples, dropped, in_cycle, samples - dropped - in_cycle, back, halted, stopped, lone);
}
