// How often does a tape like the real one halt?  Changes one block of a saved state of rulesim and runs on.
// g++ -O3 -march=native -o perturb perturb.cpp; ./rulesim 1e7 st; ./perturb st KIND SEED TAPES FACTOR
// KIND 0 swap two neighbouring blocks, 1 a + 3, 2 m + 4, 3 a + 1, 4 m + 1; each tape runs until FACTOR times the steps.
#define main rulesim_main
#include "rulesim.cpp"
#undef main
#include <cmath>
int main(int c, char **v) {
  if (c < 6 || load(v[1]) != 1) return 9;
  const auto L0 = L; const auto R0 = R; const u64 s0 = steps, x0 = sfx;
  const int kind = atoi(v[2]); std::mt19937_64 g(atoi(v[3])); const int n = atoi(v[4]); const double factor = atof(v[5]);
  int halts[64] = {}, tapes = 0, other = 0;
  for (int t = 0; t < n; t++) {
    L = L0; R = R0; steps = s0; sfx = x0;
    size_t k = 1 + g() % (L.size() - 3);
    if (kind == 0) std::swap(L[k], L[k + 1]);
    else if (kind == 1) L[k].a += 3;
    else if (kind == 2) L[k].m += 4;
    else if (kind == 3) L[k].a += 1;
    else L[k].m += 1;
    int e = 0; while (!e && steps < s0 * factor) e = run(100000);
    if (e > 1) { other++; continue; }
    tapes++; if (e) halts[(int)(2 * log10((double)steps / s0))]++; }
  printf("%s kind %d tapes %d not covered %d, halts per half decade:", v[1], kind, tapes, other);
  for (int i = 0; i < 2 * log10(factor); i++) printf(" %d", halts[i]);
  puts(""); }
