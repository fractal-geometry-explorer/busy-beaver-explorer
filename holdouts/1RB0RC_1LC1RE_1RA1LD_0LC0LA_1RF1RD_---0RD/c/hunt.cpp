// The pass map of lean/Pass.lean, 5 to 7 passes per table step (tools/c/branchmap.h), as a halt hunt.
//
//   g++ -O3 -march=native -I tools/c -o hunt holdouts/1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD/c/hunt.cpp
//   ./hunt run TARGET STATEFILE | ./hunt exact TARGET < STATEFILE
//
// A state is a line "TAG A J R PASSES", TAG 0 = y, 1 = Y: the zigzag start t(A, J, R) after PASSES passes. The state file
// of crun.c starts with the same numbers, but its TAG is 1 for y and 5 for Y.
// Passes with j = 0 more than 8 from the line r = floor(a / 3) are the table's; the others go by the jumps of c/frun.c.
#include "branchhunt.h"
typedef long long Int;
#define I Int
typedef unsigned __int128 W;
#include "fcases.h"
#undef I
using branchmap::I; using branchmap::State;

struct PassMap {  // u = a, S = a + r
  static constexpr int P = 3, G = 5, D = 3; static constexpr I GU = 4, DU = 4, DS = 3;
  static bool isGrow(double x) { return x < .75; }
  static double growX(double x) { return 4 * x / 3; }
  static double drainX(double x) { return 4 * x - 3; }
  // a = 3q + e: a' = 4q + C, r' = r - q - d (lean/Pass.lean, grow_*); Y with e = 2 is taken with the pass after it
  static void grow(int &t, int e, int &c, int &dS, int &n) {
    static const int T[2][3] = {{0, 0, 1}, {0, 0, 1}}, C[2][3] = {{2, 7, 2}, {5, 11, 10}}, d[2][3] = {{1, 4, 1}, {1, 5, 3}};
    c = 3 * C[t][e] - 4 * e; dS = C[t][e] - e - d[t][e]; n = t && e == 2 ? 2 : 1; t = T[t][e]; }
  static void drain(int &, int &c, int &dS, int &n) { c = 1; dS = 3; n = 1; }
  static I &J() { static I j = 0; return j; }  // the j of a zigzag start that is not in the table's form
  static bool one(State &s) {
    const I r = s.S - s.u, q = s.u / 3;
    if (J() || (r > q - 1 && r < q + 9)) return false;
    int c, dS, n;
    if (r <= q - 1) { drain(s.t, c, dS, n); s.u = 4 * s.u - 3 * s.S + c; } else { grow(s.t, s.u % 3, c, dS, n); s.u = (4 * s.u + c) / 3; }
    s.S += dS; s.n += n; return true; }
  static I close(const State &s) { return s.u % 3 == 1 && J() % 2 == 0 ? s.S - s.u - s.u / 3 - (s.t ? 3 : 2) : 99; }
  // one pass by whole sweeps and single frames, as jump() of c/frun.c; false on a halt
  static bool near(State &s) {
    enum { z, y, w, u, Z, Y, Wt, U };
    int t = s.t ? Y : y; Int v[3] = {s.u, J(), s.S - s.u};
    do { const Int a = v[0], b = v[1], c = v[2]; W steps;
      if ((t == w || t == Wt) && b >= 2 && c >= 1) { v[0] = a + 4 * (b / 2); v[1] = b % 2; }
      else if ((t == u && b >= 1) || (t == U && a >= 1 && b >= 1)) { v[1] = 0; v[2] = c + 2 * b; }
      else if ((t == y || t == Y) && a >= 3 && c >= 2) { const Int k = std::min(a / 3, c - 1); v[0] = a - 3 * k; v[1] = b + 2 * k; v[2] = c - k; }
      else if (fc_step(&t, v, &steps) < 0) return false;
    } while (!((t == y || t == Y) && v[0] >= 3 && v[2] >= 2));
    s = {t == Y, v[0], v[0] + v[2], s.n + 1}; J() = v[1]; return true; }
  static bool load(FILE *f, State &s) { long long a, j, r, n; if (fscanf(f, "%d %lld %lld %lld %lld", &s.t, &a, &j, &r, &n) != 5) return false; s.u = a; s.S = a + r; s.n = n; J() = j; return s.t >> 1 == 0; }
  static std::string text(const State &s) { char b[160]; snprintf(b, sizeof b, "%d %lld %lld %lld %lld\n", s.t, (long long)s.u, (long long)J(), (long long)(s.S - s.u), (long long)s.n); return b; } };

int main(int argc, char **argv) { return branchmap::Hunt<PassMap>().main(argc, argv); }
