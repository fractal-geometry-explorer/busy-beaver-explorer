// The digits one by one (tools/lean/TM/CarryWave.lean).  Digit k receives an eventually periodic list of waves and lets
// one through to digit k+1.  Prints for the first J digits the pair (t, r) for the Lean check (after t periods the digit
// has the same state again after r more) and the lengths of its list; then runs the digits above on the list of digit J
// for about SECONDS and prints the first wave each of them gets.
//   g++ -O3 -march=native -o cascade cascade.cpp && ./cascade J SECONDS      (J = 66: 1 GB)
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
typedef unsigned __int128 T;
typedef std::vector<T> V;
static int bits(T x) { int b = 0; while (x) b++, x >>= 1; return b; }
static int ones(T x) { int b = 0; while (x & 1) b++, x >>= 1; return b; }

int main(int argc, char **argv) {
  if (argc < 3) return 1;
  int J = atoi(argv[1]); double seconds = atof(argv[2]);
  const int start[] = {26, 13, 9, 6};
  V pre, per = {61};
  for (int k = 0; k < J; k++) {
    T d = k < 4 ? start[k] : 0, y = 0; V p, a, b;
    if (k >= 4 && (pre.empty() ? per : pre)[0] == 1) { printf("digit %d: HALT\n", k); return 0; }
    auto feed = [&](const V &in, V &out) {
      for (T c : in) { T n = d + c; if (n & 1) out.push_back(y + (n >> 1)), y = 0, d = (n >> 1) + 1; else y += n >> 1, d = (n >> 1) + 3; }
    };
    feed(pre, p);
    std::map<T, int> seen; int n = 0;
    while (!seen.count(d)) { seen[d] = n++; feed(per, a); }
    int r = n - seen[d];
    for (int i = 0; i < r; i++) feed(per, b);
    p.insert(p.end(), a.begin(), a.end());
    pre.swap(p); per.swap(b);
    printf("digit %d: (%d, %d), lets through %zu waves, then for ever the same %zu\n", k, n, r, pre.size(), per.size());
    if (per.empty()) { printf("no wave ever leaves digit %d again\n", k); break; }
  }
  const int M = 100; static T d[M], y[M]; static bool seen[M];
  auto t0 = std::chrono::steady_clock::now();
  for (const V *v = &pre;; v = &per) {
    for (T c : *v)
      for (int k = 0; k < M; k++) {
        T n = d[k] + c;
        if (!seen[k]) {
          seen[k] = true;
          printf("digit %d: first wave has %d bits, %d ones at the end%s\n", J + k, bits(n), ones(n), n == 1 ? "  HALT" : ""); fflush(stdout);
          if (n == 1) return 0;
        }
        if (n & 1) c = y[k] + (n >> 1), y[k] = 0, d[k] = (n >> 1) + 1; else { y[k] += n >> 1, d[k] = (n >> 1) + 3; break; }
      }
    if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > seconds) break;
  }
}
