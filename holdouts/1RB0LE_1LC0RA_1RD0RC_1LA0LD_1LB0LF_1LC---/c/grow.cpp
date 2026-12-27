// Is there a set of tapes, described by allowed pieces of K cells, that contains the real tape and never halts?
//   g++ -O2 -o grow c/grow.cpp ; ./grow START K SECONDS SEED      (START 0: this machine, 4: the mirror partner)
// Tapes are taken at visits: state C at the left end, header 11100100. A context is the last K-1 cells (fewer near the
// left end); for each context we keep which cell may follow. The last TAIL cells of a tape are kept exactly.
// Start with the contexts of the real run (N0 steps). Then again and again: join allowed pieces to a random tape, run it
// for N steps, and add everything seen at its visits. Each added piece is forced: a set of this kind that contains
// the real tapes and is closed under the run must contain it. So one halting tape shows that no such set excludes a halt.
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <cstring>
#include <deque>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef unsigned long long u64;
static const int T[6][2][3] = {{{1, 1, 1}, {0, -1, 4}}, {{1, -1, 2}, {0, 1, 0}}, {{1, 1, 3}, {0, 1, 2}},
                               {{1, -1, 0}, {0, -1, 3}}, {{1, -1, 1}, {0, -1, 5}}, {{1, -1, 2}, {-1, 0, 0}}};
static const int Z = 1 << 17, TAIL = 60, MINLEN = 40, MAXLEN = 6000, PREFIX = 400;
static const long N0 = 30000000, N = 100000;
static unsigned char t[2 * Z];
struct Ctx { unsigned char next = 0; string prefix; };  // prefix: a seen tape that leads here, if short
static int K;
static unordered_map<u64, Ctx> G;
static deque<u64> todo;
static unordered_map<u64, vector<string>> tails;
static unordered_set<string> tailSeen;

struct Window {  // the last K-1 cells, with their number as a leading 1
  u64 bits = 0; int len = 0;
  void push(int c) { bits = (bits << 1 | c) & ((1ull << (K - 1)) - 1); if (len < K - 1) len++; }
  u64 key() const { return bits | 1ull << len; }
};

static void learn(int lo, int hi) {
  while (hi >= lo && !t[hi]) hi--;
  if (hi - lo > TAIL + K) {
    string x;
    for (int j = hi - TAIL - K + 2; j <= hi; j++) x += char('0' + t[j]);
    if (tailSeen.insert(x).second) {
      Window w;
      for (int j = 0; j < K - 1; j++) w.push(x[j] - '0');
      tails[w.key()].push_back(x.substr(K - 1));
    }
  }
  Window w;
  for (int j = lo; j <= hi + 1; j++) {
    int c = j > hi ? 2 : t[j];
    Ctx &g = G[w.key()];
    if (!(g.next >> c & 1)) {
      if (!g.next && j - lo <= PREFIX) for (int q = lo; q < j; q++) g.prefix += char('0' + t[q]);
      g.next |= 1 << c;
      todo.push_back(w.key());
    }
    if (c == 2) break;
    w.push(c);
  }
}

// run from state s at cell h; true if it halts within n steps
static bool run(long n, int s, int h, int lo, int hi, long *steps) {
  static const unsigned char header[8] = {1, 1, 1, 0, 0, 1, 0, 0};
  int far = 0;
  for (long k = 0; k < n; k++) {
    const int *r = T[s][t[h]];
    if (r[0] < 0) { *steps = k; return true; }
    t[h] = r[0]; h += r[1]; s = r[2];
    if (h > hi) hi = h;
    if (h - lo > far) far = h - lo;
    if (h < lo) lo = h;
    if (h > lo || far <= 12) continue;
    far = 0;
    if (s == 2 && !memcmp(t + lo, header, 8)) learn(lo, hi);
    if (hi > Z + Z / 2 || lo < 100) break;
  }
  return false;
}

int main(int argc, char **argv) {
  if (argc < 5) { puts("usage: grow START K SECONDS SEED"); return 1; }
  int start = atoi(argv[1]); K = atoi(argv[2]);
  double secs = atof(argv[3]); mt19937_64 rnd(atoi(argv[4]));
  long steps = 0, ran = 0, halts = 0, tooLong = 0, report = 100;
  run(N0, start, Z, Z, Z, &steps);
  printf("K %d: %zu contexts from the real run\n", K, G.size());
  unordered_map<u64, int> tries;
  double t0 = clock();
  while ((clock() - t0) / CLOCKS_PER_SEC < secs && tooLong < 200000) {
    memset(t + Z - 20000, 0, 60000);
    Window w; string tape;
    auto put = [&](int c) { t[Z + tape.size()] = c; tape += char('0' + c); w.push(c); };
    if (!todo.empty() && ran % 4) {  // mostly go through a context with something new
      size_t i = rnd() % min<size_t>(todo.size(), 1000);
      u64 k = todo[i];
      const string p = G[k].prefix;
      for (char c : p) put(c - '0');
      if (p.empty() || ++tries[k] > 3) { swap(todo[i], todo.front()); todo.pop_front(); }
    }
    size_t base = tape.size();
    bool ok = true;
    for (;;) {
      if (tape.size() > base + MINLEN) {
        auto q = tails.find(w.key());
        if (q != tails.end()) { for (char c : q->second[rnd() % q->second.size()]) put(c - '0'); break; }
      }
      int m = G[w.key()].next & 3;
      if (!m) break;  // only the end can follow
      if (tape.size() > MAXLEN) { ok = false; break; }
      put(m == 3 ? int(rnd() & 1) : m == 2);
    }
    if (!ok) { tooLong++; continue; }
    ran++;
    if (run(N, 2, Z, Z, Z + tape.size(), &steps)) {
      if (++halts <= 3) printf("  halt after %ld steps, %zu cells: %s\n", steps, tape.size(), tape.c_str());
    }
    if (ran == report) {
      printf("  tapes %ld, halts %ld, contexts %zu\n", ran, halts, G.size()); fflush(stdout); report *= 3;
    }
  }
  printf("K %d end: tapes %ld, halts %ld, contexts %zu\n", K, ran, halts, G.size());
}
