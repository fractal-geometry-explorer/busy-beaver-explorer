// Does a stage of the run halt for some other stored text?  Machine 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---, tapes written from the left end.
// Right after an opening the tape is 01001, then letters U = 001011 and V = 0001001, then a middle piece, then n copies of u = 101100, then
// 10101011000101; the head is on its first cell in state B.
//   g++ -O2 -march=native -o any_text any_text.cpp
//   ./any_text all L N STEPS          every text of up to L letters, n = 1..N, no middle piece
//   ./any_text random COUNT L STEPS SEED M    COUNT texts of L letters (V with chance 0.3), n = 10..69; middle piece: M = 0 none,
//                                     1 the real one after step 70,715,160, 2 that one cut and joined at two random places
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef vector<unsigned char> Tape;
const char *M = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
int W[6][2], D[6][2], Q[6][2];
const string END = "10101011000101", LET[2] = {"001011", "0001001"};

// steps until the halt, or -1
long run(const string &z, long steps) {
  static Tape t(1 << 20);
  const int o = 1 << 19;
  int x = o, s = 1, lo = o, hi = o + z.size();
  for (size_t i = 0; i < z.size(); i++) t[o + i] = z[i] - '0';
  long i = 0, res = -1;
  for (; i < steps; i++) {
    int b = t[x];
    if (Q[s][b] < 0) { res = i; break; }
    t[x] = W[s][b]; x += D[s][b]; s = Q[s][b];
    if (x < lo) lo = x;
    if (x > hi) hi = x;
  }
  fill(t.begin() + lo - 1, t.begin() + hi + 2, 0);
  return res;
}

string middle() {                                   // the piece between the text and the row of u on the real tape
  Tape t(1 << 20);
  int x = 1 << 19, s = 0, lo = x, hi = x;
  for (long i = 0; i <= 70715160; i++) {
    int b = t[x];
    t[x] = W[s][b]; x += D[s][b]; s = Q[s][b];
    lo = min(lo, x); hi = max(hi, x);
  }
  string z, row;
  for (int y = x; y <= hi; y++) z += char('0' + t[y]);
  size_t k = 5;
  for (;;) {
    if (!z.compare(k, 6, LET[0])) k += 6;
    else if (!z.compare(k, 7, LET[1])) k += 7;
    else break;
  }
  for (int i = 0; i < 100; i++) row += "101100";
  return z.substr(k, z.find(row) - k);
}

int main(int c, char **v) {
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *p = M + 7 * s + 3 * b;
    W[s][b] = p[0] == '1'; D[s][b] = p[1] == 'R' ? 1 : -1; Q[s][b] = p[2] == '-' ? -1 : p[2] - 'A';
  }
  long tapes = 0, halts = 0;
  auto test = [&](const string &text, int n, long steps) {
    string z = "01001" + text;
    for (int i = 0; i < n; i++) z += "101100";
    long r = run(z + END, steps);
    tapes++;
    if (r >= 0 && ++halts <= 3) printf("halt after %ld steps: %s\n", r, (z + END).c_str());
  };
  if (string(v[1]) == "all") {
    for (int l = 0; l <= atoi(v[2]); l++) for (long w = 0; w < 1l << l; w++) {
      string z;
      for (int i = 0; i < l; i++) z += LET[w >> i & 1];
      for (int n = 1; n <= atoi(v[3]); n++) test(z, n, atof(v[4]));
    }
  } else {
    mt19937_64 g(atol(v[5]));
    const int mode = atoi(v[6]);
    const string J = mode ? middle() : "";
    for (long k = 0; k < atol(v[2]); k++) {
      string z;
      for (int i = 0; i < atoi(v[3]); i++) z += LET[g() % 10 < 3];
      if (mode == 1) z += J;
      if (mode == 2) { size_t a = g() % J.size(), b = g() % J.size(); z += J.substr(0, a) + J.substr(b); }
      test(z, 10 + g() % 60, atof(v[4]));
    }
  }
  printf("%ld tapes, %ld halt\n", tapes, halts);
}
