// The run of 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA as the recursion of lean/Recursion.lean.
//   g++ -O2 -o recursion recursion.cpp && ./recursion 1e11                the real run (12 s; 7e11 in under 2 minutes)
//   ./recursion near K0 K1 SEED SECONDS     runs like the real one: at step K0 every block grows by 4*(0..3), then on to K1
//   ./recursion rand LO HI SEED SECONDS     random lists of 12 blocks of LO..HI cells, calls from random cells: how often a halt?
// Prints how small the sums of 2 and 3 neighbouring block lengths get (a halt needs three tiny blocks in a row).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <vector>
typedef long long ll;
struct Block { int e; ll n; };
static std::vector<Block> l;
static ll k = 1, calls = 0, sum2[40], sum3[40], small3 = 1LL << 60, small3at = 0;
static bool halted = false;
static int farEnd(const Block &d) { return (d.n & 1) ? d.e : 1 - d.e; }
static void push(Block d) {
  if (!d.n) return;
  if (l.empty()) { if (d.n == 1 && d.e == 0) return; if (farEnd(d) == 1) d.n++; l.push_back(d); }
  else if (l.back().e != farEnd(d)) { l.back().n += d.n; l.back().e = d.e; }
  else l.push_back(d);
}
static Block pop() { if (l.empty()) return {0, 1}; Block d = l.back(); l.pop_back(); return d; }
// C on the 1 that ends the last block.  Returns true if the head comes back in F, false for B.
static bool call() {
  if (halted) return false;
  calls++;
  int sz = l.size();
  if (sz >= 5) {
    ll a = l[sz - 2].n + l[sz - 3].n, b = a + l[sz - 4].n;
    if (a < 40) sum2[a]++;
    if (b < 40) sum3[b]++;
    if (b < small3) { small3 = b; small3at = k; }
  }
  ll n = pop().n, q = (n - 1) / 4 * 4; int m = n - q; k += 2 * q;
  auto back = [&](bool f) { if (!q) return f; push({1, q}); k += q; return false; };
  if (m == 2) { k += 5; push({1, 1}); push({1, 1}); return back(false); }
  if (m == 4) { k += 13; Block y = pop(); push({1 - y.e, y.n - 1}); push({1, 3}); push({1, 2}); return back(false); }
  if (m == 1) {
    Block y = pop();
    if (y.n >= 2) { k += 5; push({y.e, y.n - 2}); push({1, 3}); return back(false); }
    k += 2; call(); push({1, 2}); k += 2; return back(false);
  }
  k += 3;
  if (call()) { push({1, 1}); k += 2; call(); push({1, 2}); k += 2; return back(false); }
  k += 1; call(); push({1, 2}); k += 3;
  if (call()) { halted = true; return false; }  // third call back in F: a halt if a 1 follows; not seen otherwise
  push({0, 1}); k += 1; return back(true);
}
int main(int argc, char **argv) {
  if (argc > 5 && !strcmp(argv[1], "rand")) {
    int lo = atoi(argv[2]), hi = atoi(argv[3]); std::mt19937_64 rng(atoi(argv[4])); double secs = atof(argv[5]);
    ll runs = 0, stops = 0; clock_t t0 = clock();
    while (clock() - t0 < secs * CLOCKS_PER_SEC) {
      runs++; l.clear(); halted = false;
      std::vector<Block> g; int e = 1;
      for (int i = 0; i < 12; i++) { g.push_back({e, lo + (ll)(rng() % (hi - lo + 1))}); e = farEnd(g.back()); }
      for (int i = 11; i >= 0; i--) push(g[i]);
      for (int t = 0; t < 100 && !halted; t++) {
        Block x = pop(); ll d = 1 + rng() % 12; if ((d - x.n) & 1) d++;
        push({1, d}); if (call()) push({1, 2});
      }
      stops += halted;
    }
    printf("blocks %d..%d: %lld lists, %lld calls, %lld reach a halting third call\n", lo, hi, runs, calls, stops);
  } else if (argc > 5 && !strcmp(argv[1], "near")) {
    ll K0 = (ll)atof(argv[2]), K1 = (ll)atof(argv[3]), runs = 0, stops = 0; std::mt19937_64 rng(atoi(argv[4])); double secs = atof(argv[5]);
    push({1, 1});
    while (k < K0) { k += 1; call(); push({1, 2}); k += 2; }
    std::vector<Block> base = l; ll k0 = k; clock_t t0 = clock();
    calls = 0; memset(sum2, 0, sizeof sum2); memset(sum3, 0, sizeof sum3);
    while (clock() - t0 < secs * CLOCKS_PER_SEC) {
      runs++; k = k0; halted = false; l = base;
      for (Block &b : l) b.n += 4 * (rng() % 4);
      while (k < K1 && !halted) { k += 1; call(); push({1, 2}); k += 2; }
      stops += halted;
    }
    printf("steps %lld to %lld: %lld runs, %lld calls, %lld reach a halting third call\n", K0, K1, runs, calls, stops);
  } else {
    ll S = (ll)atof(argc > 1 ? argv[1] : "1e10");
    push({1, 1});
    while (k < S && !halted) { k += 1; call(); push({1, 2}); k += 2; }
    ll ones = 0; for (Block &b : l) ones += (b.n + b.e) / 2;
    printf("%s step %lld, ones %lld, blocks %zu, calls %lld\n", halted ? "HALTING THIRD CALL near" : "no halt up to", k, ones, l.size(), calls);
    printf("smallest sum of three neighbouring blocks: %lld at step %lld\n", small3, small3at);
  }
  for (ll *s : {sum2, sum3}) { printf(s == sum2 ? "sums of two:  " : "sums of three:"); for (int i = 2; i < 30; i++) printf(" %d:%lld", i, s[i]); puts(""); }
}
