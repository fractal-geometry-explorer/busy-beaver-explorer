// Does the low part of a ray machine keep gaining pairs `10`, whatever stands beyond it?  A test on random far tapes.
//
// usage: fartapes MACHINE ARRIVALS GAIN Q1 Q2 L CELLS TAPES SEED CYCLES PAIRS
//   e.g. fartapes 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB 2212121121221121 8 A B B 60 1000 5 40 40
//
// The low part (left of the cut) is replaced by its proved or observed effect: in each cycle the ray arrives once per letter
// of ARRIVALS, in state Q1 (letter 1) or Q2 (letter 2), at a stretch of PAIRS pairs `10` with CELLS random cells behind it and
// blank tape after them; the leftward ray (state L, on `00`) must come back each time, and the cycle then adds GAIN pairs.
// For every tape: does the head halt, stay away, come back in another form, use the stretch up, or is it still going round
// after CYCLES cycles?  Deterministic for a given seed.  An experiment, not a proof.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;

static int W[6][2], D[6][2], N[6][2];

int main(int argc, char** argv) {
  if (argc != 12) { fprintf(stderr, "see the head of the file for the usage\n"); return 2; }
  string M = argv[1], Q = argv[2];
  int gain = atoi(argv[3]), q1 = argv[4][0] - 65, q2 = argv[5][0] - 65, L = argv[6][0] - 65;
  int cells = atoi(argv[7]), tapes = atoi(argv[8]), cycles = atoi(argv[10]), pairs = atoi(argv[11]);
  mt19937_64 rnd(atoll(argv[9]));
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    string t = M.substr(s * 7 + b * 3, 3);
    W[s][b] = t[0] == '1'; D[s][b] = t[1] == 'R' ? 1 : -1; N[s][b] = t[2] == '-' ? -1 : t[2] - 65;
  }
  const int right = 60000, size = 2 * (gain * cycles + pairs) + cells + right;
  vector<char> T(size);
  map<string, int> res;
  vector<int> last;                       // pairs left at the end, tapes that still go round
  vector<double> used;                    // pairs lost per cycle, tapes that use the stretch up
  for (int t = 0; t < tapes; t++) {
    fill(T.begin(), T.end(), 0);
    int o = 2 * gain * cycles, count = pairs;
    for (int i = 0; i < pairs; i++) T[o + 2 * i] = 1;
    for (int i = 0; i < cells; i++) T[o + 2 * pairs + i] = rnd() & 1;
    string out = "still going round";
    int k = 0;
    for (; k < cycles && out == "still going round"; k++) {
      for (char q : Q) {
        int s = q == '1' ? q1 : q2, h = o; long n = 0; bool gone = false;
        while (true) {
          if (h >= o + 8) gone = true;
          if (gone && h == o) break;
          if (++n > 3000000 || h >= size - 2) { out = "stays away (3,000,000 steps)"; break; }
          int b = T[h];
          if (N[s][b] < 0) { out = "halts"; break; }
          T[h] = W[s][b]; h += D[s][b]; s = N[s][b];
          if (h < o) { out = "comes back in another form"; break; }
        }
        if (out != "still going round") break;
        if (s != L || T[o] || T[o + 1]) { out = "comes back in another form"; break; }
        T[o] = 1;
        for (count = 0; T[o + 2 * count] == 1 && T[o + 2 * count + 1] == 0; count++) {}
        if (count < 5) { out = "uses the stretch up"; used.push_back((pairs + gain * k - count) / (k + 1.0) - gain); break; }
      }
      if (out != "still going round") break;
      o -= 2 * gain;
      for (int i = 0; i < gain; i++) { T[o + 2 * i] = 1; T[o + 2 * i + 1] = 0; }
      count += gain;
    }
    res[out]++;
    if (out == "still going round") last.push_back(count);
  }
  for (auto& p : res) printf("%6d  %s\n", p.second, p.first.c_str());
  sort(last.begin(), last.end());
  if (last.size()) printf("pairs at the end, from %d: least %d, median %d, most %d\n", pairs, last[0], last[last.size() / 2], last.back());
  sort(used.begin(), used.end());
  if (used.size()) printf("net loss per cycle where the stretch is used up, about: median %.1f\n", used[used.size() / 2]);
}
