// Does the left end of the tape repeat?  At every step to a new leftmost cell, count the distinct words of the k cells
// next to the left end (with the state), for several k.  A repeating end gives a number that stops growing.
//
//   g++ -O3 -o leftwords leftwords.cpp
//   ./leftwords 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC A 1e10      (machine, start state, steps; about 1 min)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: leftwords MACHINE START STEPS\n"); return 2; }
  int next[12], s = argv[2][0] - 'A';  // next: write | right << 1 | state << 2, or -1
  for (int q = 0; q < 6; q++)
    for (int b = 0; b < 2; b++) {
      const char *p = argv[1] + 7 * q + 3 * b;
      next[2 * q + b] = p[0] == '-' ? -1 : (p[0] - '0') | (p[1] == 'R') << 1 | (p[2] - 'A') << 2;
    }
  const int half = 1 << 22, sizes[] = {8, 16, 32, 64, 128, 256, 512};
  vector<unsigned char> tape(2 * half);
  unordered_set<uint64_t> seen[7];  // 64-bit hashes of the words
  int h = half, lo = half;
  long events = 0, report = 1000000;
  const long steps = (long)atof(argv[3]);
  for (long n = 1; n <= steps; n++) {
    int e = next[2 * s + tape[h]];
    if (e < 0) { printf("halt at step %ld\n", n - 1); return 0; }
    tape[h] = e & 1; h += (e & 2) - 1; s = e >> 2;
    if (h < 1 || h > 2 * half - 2) { printf("tape too short at step %ld\n", n); return 1; }
    if (h < lo) {
      lo = h; events++;
      uint64_t x = 1469598103934665603ull ^ s;
      for (int k = 0, i = 0; k < 7; k++) {
        for (; i < sizes[k]; i++) { x = (x ^ (tape[lo + 1 + i] + 7)) * 1099511628211ull; x ^= x >> 31; }
        seen[k].insert(x);
      }
    }
    if (n == report) {
      report *= 10;
      printf("%ld steps, %ld new leftmost cells, distinct words:", n, events);
      for (int k = 0; k < 7; k++) printf(" %d:%zu", sizes[k], seen[k].size());
      puts("");
    }
  }
}
