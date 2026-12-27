// DeepMind's map of this machine (lean/DMMap.lean), several left steps and walls per table step (tools/c/branchmap.h),
// as a halt hunt. It counts walls, as c/fastlr.c does.
//
//   g++ -O3 -march=native -I tools/c -o hunt holdouts/1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---/c/hunt.cpp
//   ./hunt run WALLS STATEFILE | ./hunt exact WALLS < STATEFILE
//
// A state is a line "K M B WALLS": C(M, K, B) after that many walls. In the table's form K is 0 or 1.
//   left step (left_step in lean/Batch.lean)  C(3q + r, k, b) -> C(4q + 2k + 2 + 2[r = 1], 1, b - q - 2)
//   wall      (wall_step in lean/Batch.lean)  C(m, k, b), m > 3b -> C(m - 3b + 1, 0, 2(k + 2b) + 2)
// Within 60 of m = 3b, and for K > 1, the clauses of DM.next are taken, the sweeps at once.
#include "branchhunt.h"
using branchmap::I; using branchmap::State;

struct WallMap {  // u = m, t = k, S = m + 2k + b
  static constexpr int P = 3, G = 5, D = 3; static constexpr I GU = 4, DU = 4, DS = 3;
  static bool isGrow(double x) { return x < .75; }
  static double growX(double x) { return 4 * x / 3; }
  static double drainX(double x) { return 4 * x - 3; }
  static void grow(int &t, int r, int &c, int &dS, int &n) { const int e = r == 1 ? 2 : 0; c = 3 * (2 * t + 2 + e) - 4 * r; dS = 2 + e - r; n = 0; t = 1; }
  static void drain(int &t, int &c, int &dS, int &n) { c = 6 * t + 1; dS = 3; n = 1; t = 0; }
  static bool one(State &s) {
    const I d = s.u - 3 * (s.S - s.u - 2 * s.t);
    if (s.t > 1 || (d <= 60 && d >= -60) || s.u < 3) return false;
    int c, dS, n;
    if (d > 0) { drain(s.t, c, dS, n); s.u = 4 * s.u - 3 * s.S + c; } else { grow(s.t, s.u % 3, c, dS, n); s.u = (4 * s.u + c) / 3; }
    s.S += dS; s.n += n; return true; }
  static I close(const State &s) { const I b = s.S - s.u - 2 * s.t; return s.t <= 1 && s.u >= 3 && b >= 1 ? s.u - 3 * b - 1 : 99; }
  // the clauses of DM.next until a sweep has ended in a left step, a wall or the halt
  static bool near(State &s) {
    I m = s.u, k = s.t, b = s.S - m - 2 * k;
    const I j = std::min(m / 3, b); m -= 3 * j; k += 2 * j; b -= j;
    if (b == 0) { m++; b = 2 * k + 2; k = 0; s.n++; }
    else if (m == 0) { if (b == 1) { m = 2 * k + 3; k = 0; b = 2; } else { m = 2 * k + 2; k = 1; b -= 2; } }
    else if (m == 1 && k == 0) { m = 0; b += 2; }
    else if (m == 2 && k == 0) { if (b >= 2) return false; m = 0; k = 1; b = 0; }
    else if (m == 2 && k == 1) m = 0;
    else { const I up = m == 1 ? 2 : 0; if (b == 1) { m = 2 * k + 3 + up; k = 0; b = 2; } else { m = 2 * k + 2 + up; k = 1; b -= 2; } }
    s.u = m; s.t = k; s.S = m + 2 * k + b; return true; }
  static bool load(FILE *f, State &s) { long long m, b, n; if (fscanf(f, "%d %lld %lld %lld", &s.t, &m, &b, &n) != 4) return false; s.u = m; s.S = m + 2 * s.t + b; s.n = n; return true; }
  static std::string text(const State &s) { char b[128]; snprintf(b, sizeof b, "%d %lld %lld %lld\n", s.t, (long long)s.u, (long long)(s.S - s.u - 2 * s.t), (long long)s.n); return b; } };

int main(int argc, char **argv) { return branchmap::Hunt<WallMap>().main(argc, argv); }
