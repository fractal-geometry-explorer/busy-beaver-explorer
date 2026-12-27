// Plant the pair 00 1 00 in a machine's own tape and see how many of the four heads of the halt chain come (README, section 11).
//   g++ -O3 -std=c++17 -o /tmp/plant holdouts/halving-cascade/c/plant.cpp
//   while read t s m; do /tmp/plant $t $s 1e8 4000 $m; done < holdouts/halving-cascade/c/nine.txt
// arguments: table (mirrored where the core is), the states a and c of the core, steps, pairs per part of the tape, name to print.
// The machine runs to the first time after STEPS that it reaches a new cell on the right.  The tape left of a random cell x is
// kept, up to four cells of ground and the pair are put there, clean ground behind it, and the head leaves the pair to the left.
// Each halt is run again with the plain table.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
typedef unsigned char u8;
int W[12], D[12], S[12];

int main(int argc, char** v) {
  if (argc < 6) { fputs("plant TABLE AC STEPS PAIRS NAME\n", stderr); return 2; }
  const char* t = v[1];
  const int A = v[2][0] - 'A', C = v[2][1] - 'A', N = atoi(v[4]);
  const double T = atof(v[3]);
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char* q = t + 7 * s + 3 * b; int k = 2 * s + b;
    if (q[0] == '-') S[k] = -1; else { W[k] = q[0] - '0'; D[k] = q[1] == 'R' ? 1 : -1; S[k] = q[2] - 'A'; }
  }
  const int F = S[2 * A + 1];
  std::vector<u8> a(size_t(1) << 27, 0);
  long p = a.size() / 2, lo = p, hi = p; int s = 0; uint64_t n = 0;
  for (;; n++) {
    if (p < lo) lo = p;
    if (p > hi) { hi = p; if (n >= T) break; }
    int k = 2 * s + a[p];
    if (S[k] < 0) { puts("halt"); return 0; }
    a[p] = W[k]; p += D[k]; s = S[k];
  }
  long len = hi - lo; std::mt19937_64 rng(7);
  printf("%s step %.3g length %ld\n", v[5], (double)n, len);
  const char* part[] = {"left third", "middle third", "right third", "last 5%"};
  for (int z = 0; z < 4; z++) {
    long cnt[6] = {}, bad = 0, keep = 0, keepHalt = 0;   // heads that came in the turning phase 0..4, 5: undecided (left the tape or over 2e8 steps)
    for (int i = 0; i < N; i++) {
      long x = z < 3 ? lo + len * z / 3 + rng() % (len / 3) : hi - len / 20 + rng() % (len / 20);
      std::vector<u8> q(a.begin() + (lo - 300), a.begin() + x);
      for (int f = rng() % 4; f > 0; f--) q.push_back(1 - q.back());
      if (q.back() == 0) q.push_back(1);
      long at = q.size() - 1;    // the head, on a 1
      long e = at, f0 = 0;       // the nearest defect: does it keep the rule of section 12?
      while (e > 0 && q[e - 1] != q[e]) e--;
      while (e - 1 - f0 >= 0 && q[e - 1 - f0] == q[e]) f0++;
      bool rule = !(q[e] == 0 && f0 == 3 && (at + 1 - e) % 4 != 2);
      keep += rule;
      for (u8 c : {1, 0, 0, 1, 0, 0}) q.push_back(c);
      long E = q.size();         // the pair ends before E, all through its four stages
      for (int j = 0; j < 300; j++) q.push_back(1 - q.back());
      std::vector<u8> q0 = q;
      long h = at; int st = A, stage = 0, res = -1;
      for (uint64_t m = 0; m < 200000000ull; m++) {
        if (h <= 1) { res = 5; break; }
        if (h >= E + 10) { res = stage; break; }
        int k = 2 * st + q[h], w = W[k], d = D[k], u = S[k];
        if (st == C && q[h] == 0) {                       // the core's move; it halts on 0 0 1
          if (q[h + 1] == 0) { res = q[h + 2] == 1 && h + 3 >= E - 1 ? 4 : 5; break; }
          if (stage == 0 && h + 4 == E && !q[h + 2] && !q[h + 3]) stage = 1;
          w = 1; d = -1; u = F;
        }
        if (st == A && stage == 1 && h + 5 == E && q[h] && q[h + 1] && q[h + 2] && !q[h + 3] && !q[h + 4]) stage = 2;
        if (st == A && stage == 2 && h + 3 == E && q[h] && !q[h + 1] && !q[h + 2]) stage = 3;
        q[h] = w; h += d; st = u;
      }
      cnt[res < 0 ? 5 : res]++;
      if (res == 4) keepHalt += rule;
      if (res == 4) {                                     // again, with the plain table
        long g = at; int r = A; bool ok = false;
        for (uint64_t m = 0; m < 1000000000ull && g >= 0 && g < (long)q0.size(); m++) {
          int k = 2 * r + q0[g];
          if (S[k] < 0) { ok = true; break; }
          q0[g] = W[k]; g += D[k]; r = S[k];
        }
        bad += !ok;
      }
    }
    printf("  %-13s", part[z]);
    for (int j = 0; j < 6; j++) printf(" %6.2f%%", 100. * cnt[j] / N);
    printf("  rule kept by %ld pairs, %ld of them halt", keep, keepHalt);
    if (bad) printf("  NOT CONFIRMED %ld", bad);
    puts("");
  }
}
