// One stage of the run from a chosen text: 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---, tapes written from the left end, state B on the first cell.
// Start: 01001, a text in U = 001011 and V = 0001001, optional junk, u^n with u = 101100, then 10101011000101 (see any_text.cpp).
//   g++ -O2 -march=native -o stages stages.cpp
//   ./stages sample L PV N COUNT SEED   random texts of L letters (V with chance PV), u^N, no junk, run until a tape with at least 2L opened
//                                       letters.  Prints: steps, letters, length of the middle piece, n, end, middle piece, new text
//   ./stages flip L N SEED              a random text and the L texts that differ from it in one letter: how much of the new text is the same
//   ./stages junk CELLS COUNT SEED STEPS   random junk after 20 letters: when do the tapes halt?
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
using namespace std;
const char *M = "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---";
int W[6][2], D[6][2], Q[6][2];
const string LET[2] = {"001011", "0001001"}, ROW = "101100", END = "10101011000101";
vector<unsigned char> t(1 << 21);

struct Stage { int kind = 0; long steps = 0; string text, middle, end; int n = 0; };   // kind 0: out of steps, 1: opened, 2: halt

Stage run(const string &z, long limit, size_t letters) {           // letters = 0: do not look for an opening
  const int o = 1 << 20;
  int x = o, s = 1, lo = o, hi = o + z.size();
  for (size_t i = 0; i < z.size(); i++) t[o + i] = z[i] - '0';
  Stage r;
  for (; r.steps < limit && !r.kind; r.steps++) {
    const int b = t[x];
    if (Q[s][b] < 0) { r.kind = 2; break; }
    t[x] = W[s][b]; x += D[s][b]; s = Q[s][b];
    if (x > hi) hi = x;
    if (x >= lo) continue;
    lo = x;
    if (!letters || s != 1 || !t[lo + 1] || t[lo + 2] || t[lo + 3] || !t[lo + 4]) continue;
    int k = lo + 5;
    auto at = [&](const string &p) { for (size_t j = 0; j < p.size(); j++) if (t[k + j] != p[j] - '0') return false; return true; };
    r.text.clear();
    for (;;) {
      if (at(LET[0])) k += 6, r.text += 'u';
      else if (at(LET[1])) k += 7, r.text += 'v';
      else break;
    }
    if (r.text.size() < letters) continue;
    int e = hi;
    while (!t[e]) e--;
    string rest;
    for (int y = k; y <= e; y++) rest += char('0' + t[y]);
    size_t a = rest.rfind(ROW + ROW + ROW + ROW + ROW), f = a;
    if (a == string::npos) continue;
    while (!rest.compare(f, 6, ROW)) f += 6;
    while (a >= 6 && !rest.compare(a - 6, 6, ROW)) a -= 6;
    r.kind = 1; r.middle = rest.substr(0, a); r.n = (f - a) / 6; r.end = rest.substr(f);
  }
  fill(t.begin() + lo - 1, t.begin() + hi + 2, 0);
  return r;
}

string tape(const string &text, const string &junk, int n) {
  string z = "01001";
  for (char c : text) z += LET[c == 'v'];
  z += junk;
  for (int i = 0; i < n; i++) z += ROW;
  return z + END;
}

int main(int c, char **v) {
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *p = M + 7 * s + 3 * b;
    W[s][b] = p[0] == '1'; D[s][b] = p[1] == 'R' ? 1 : -1; Q[s][b] = p[2] == '-' ? -1 : p[2] - 'A';
  }
  const string mode = c > 1 ? v[1] : "";
  const int L = c > 2 ? atoi(v[2]) : 0;
  mt19937_64 g(mode == "flip" ? atol(v[4]) : mode == "sample" ? atol(v[6]) : atol(v[4]));
  auto random_text = [&](int l, double pv) { string w; for (int i = 0; i < l; i++) w += g() % 1000 < pv * 1000 ? 'v' : 'u'; return w; };
  if (mode == "sample") {
    for (int i = 0; i < atoi(v[5]); i++) {
      const string w = random_text(L, atof(v[3]));
      const Stage r = run(tape(w, "", atoi(v[4])), 60000000, 2 * L);
      if (r.kind != 1) printf("%s %s\n", r.kind ? "HALT" : "none", w.c_str());
      else printf("%ld %zu %zu %d %s %s %s\n", r.steps, r.text.size(), r.middle.size(), r.n, r.end.c_str(), r.middle.empty() ? "-" : r.middle.c_str(), r.text.c_str());
    }
  } else if (mode == "flip") {
    const string w = random_text(L, 0.3);
    const Stage a = run(tape(w, "", atoi(v[3])), 60000000, 2 * L);
    printf("%s: %zu letters\n", w.c_str(), a.text.size());
    for (int i = 0; i < L; i++) {
      string x = w;
      x[i] = x[i] == 'u' ? 'v' : 'u';
      const Stage b = run(tape(x, "", atoi(v[3])), 60000000, 2 * L);
      if (b.kind != 1) { printf("letter %d changed: no opening\n", i + 1); continue; }
      size_t p = 0, q = 0;
      const size_t A = a.text.size(), B = b.text.size();
      while (p < A && p < B && a.text[p] == b.text[p]) p++;
      while (q < A && q < B && a.text[A - 1 - q] == b.text[B - 1 - q]) q++;
      printf("letter %d changed: %zu letters, the first %zu and the last %zu agree\n", i + 1, B, p, q);
    }
  } else if (mode == "junk") {
    long count[40] = {0}, halts = 0;
    for (int i = 0; i < atoi(v[3]); i++) {
      string j;
      for (int k = 0; k < L; k++) j += char('0' + g() % 2);
      const Stage r = run(tape(random_text(20, 0.3), j, 5 + g() % 30), atof(v[5]), 0);
      if (r.kind == 2) halts++, count[(int)log2(r.steps + 1)]++;
    }
    printf("%s tapes, %ld halt; halting after 2^k to 2^(k+1) steps:", v[3], halts);
    for (int k = 0; k < 40; k++) if (count[k]) printf(" k=%d:%ld", k, count[k]);
    puts("");
  }
}
