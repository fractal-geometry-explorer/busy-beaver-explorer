// The part of the tape between the settled zone and the other end, for 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- (start 0)
// and its mirror twin 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- (start 4).
//   ./pieces tape START STEP              at the first visit to the left end after STEP: length of the zone, of the inner part
//                                         (up to the first run of 60 letters u = 101100), and of that run
//   ./pieces random N STEPS LEN SEED P..  N tapes: header 11100100, LEN pieces chosen at random from P.., ten u, blank;
//                                         how many of them halt within STEPS steps, with up to four of them
// g++ -O2 -o pieces pieces.cpp
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
using std::string;
static const int T[6][2][3] = {{{1,1,1},{0,-1,4}}, {{1,-1,2},{0,1,0}}, {{1,1,3},{0,1,2}},   // write, move, state
                               {{1,-1,0},{0,-1,3}}, {{1,-1,1},{0,-1,5}}, {{1,-1,2},{-1,0,0}}};
static const int Z = 1 << 18;
static unsigned char t[2 * Z];
static int s, h;
static bool step() {
  const int* r = T[s][t[h]];
  if (r[0] < 0) return false;
  t[h] = r[0]; h += r[1]; s = r[2];
  return true;
}
int main(int c, char** v) {
  if (c == 4 && !strcmp(v[1], "tape")) {
    s = atoi(v[2]); h = Z; int lo = h, far = 0; long from = atof(v[3]);
    auto is = [&](int at, const char* w) { for (int i = 0; w[i]; i++) if (t[at + i] != w[i] - '0') return false; return true; };
    for (long k = 1; step(); k++) {
      if (h - lo > far) far = h - lo;
      if (h < lo) lo = h;
      if (h > lo || far <= 40) continue;
      far = 0;
      if (k < from || s != 2 || !is(lo, "11100100")) continue;
      int j = lo + 8, n = 0, start = 0;
      for (;;) if (is(j, "101100")) j += 6; else if (is(j, "0101101")) j += 7; else break;
      for (int i = j; i < 2 * Z - 7 && n < 60; i++) for (n = 0, start = i; is(start + 6 * n, "101100"); n++) {}
      return printf("step %ld: zone %d cells, inner part %d cells, then u %d times\n", k, j - lo, start - j, n), 0;
    }
    return 0;
  }
  if (c < 7 || strcmp(v[1], "random")) return puts("usage: see the head of the file"), 1;
  int n = atoi(v[2]), len = atoi(v[4]), halts = 0; long N = atof(v[3]); std::mt19937 rng(atoi(v[5]));
  std::vector<string> P(v + 6, v + c);
  for (int i = 0; i < n; i++) {
    string w = "11100100", name;
    for (int j = 0; j < len; j++) { const string& p = P[rng() % P.size()]; w += p; name += p + " "; }
    for (int j = 0; j < 10; j++) w += "101100";
    memset(t, 0, sizeof t);
    for (size_t j = 0; j < w.size(); j++) t[Z + j] = w[j] - '0';
    s = 2; h = Z; long k = 0;
    while (k < N && step()) k++;
    if (k < N && halts++ < 4) printf("  halts after %ld steps: %s\n", k, name.c_str());
  }
  printf("%d of %d tapes halt within %ld steps\n", halts, n, N);
}
