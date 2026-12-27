// map_states N ROUNDS EVERY : the states of `run N ROUNDS s0` of lean/MapRun.lean after every EVERY rounds, one line each:
//   rounds t u l1 l2 ...      (t blocks of one 1 next to the head, then the blocks l; u units of 2^41 machine steps)
// The same program as `gen`, `spin`, `go` and `wall` there. Nothing is trusted about it: Lean runs every piece again.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef unsigned long long u64;
static vector<u64> T;  // the blocks, the one nearest the head last
static u64 t = 0, u = 0;
static inline u64 ticks(u64 k) { return (k >> 20) * (k >> 20); }

// one record, the last block being at least 2; false when the machine halts (then the state is spoilt)
static bool record() {
  size_t c = T.size() - 1;
  u64 b = T[c] - 2;
  for (;;) {
    u64 k = b / 2, a = c ? T[c - 1] : 0;
    u += ticks(k);
    if (b % 2 == 0) {
      T[c] = k + 1;
      if (c == 0) T.insert(T.begin(), {1, k + 2});
      else {
        T[c - 1] = a + k + 2;
        if (c == 1) T.insert(T.begin(), 1);
        else T[c - 2]++;
      }
      return true;
    }
    if (a + k == 0) return false;
    T[c] = k + 2;
    b = a + k - 1;
    if (c == 0) T.insert(T.begin(), 0);  // the place of the next block, written in the next pass
    else c--;
  }
}
// one step of `gen`: a block of one 1 joins the tail, or one record
static bool step() {
  if (T.back() == 1) { T.pop_back(); t++; return true; }
  return record();
}

int main(int argc, char **argv) {
  if (argc < 4) return fprintf(stderr, "usage: map_states N ROUNDS EVERY\n"), 2;
  u64 n = atoll(argv[1]), rounds = atoll(argv[2]), every = atoll(argv[3]);
  T = {1, 3};
  for (u64 m = 1; m <= rounds; m++) {
    if (!step()) return printf("HALT\n"), 1;
    if (T.size() >= 3)
      for (u64 i = 0; i < n; i++) {
        bool last = T.size() == 3 && T.back() == 1;  // `spin` stops when fewer than three blocks are left
        if (!step()) return printf("HALT\n"), 1;
        if (last) break;
      }
    if (m % every == 0) {
      printf("%llu %llu %llu", m, t, u);
      for (size_t i = T.size(); i-- > 0;) printf(" %llu", T[i]);
      printf("\n");
      fflush(stdout);
    }
  }
}
