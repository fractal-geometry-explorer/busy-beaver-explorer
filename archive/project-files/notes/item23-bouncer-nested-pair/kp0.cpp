// kgram_parity_ctl: closed-set search where each side of the head window is described by
//   (1) a k-gram language learned from the machine's own run (every k consecutive cells, read from the far end
//       towards the head with the blank tape as leading 0s, must be one seen in the run), and
//   (2) run parity: every completed run of equal cells has odd length, except runs that start in the first M cells
//       after the first 1 from the far end (the end zone; M = 0 on a side means no zone) and the first run of 1s on
//       the left when EXEMPT_FIRST_LEFT is set (the left block of 1RB0RF_...).
//
// usage: kgram_parity_ctl MACHINE K k ML MR LEARN_STEPS [T] [MAXCFG]
//   K: the exact window is 2K+1 cells; k <= 12; LEARN_STEPS: steps of the real run from blank used to learn the
//   k-grams (beyond the window on each side: next to the window at every step, whole sides every 4096 steps); T: start from the real configuration after T steps
//   (default 0: blank tape).
// Env RSINGLE=1: on the right, no two adjacent 0s after the blank (end zone included). LMIN3=1: on the left, every
// completed run of 1s outside exempt runs has length >= 3.
// Prints CLOSED and "result NONHALT" only if the reachable abstract set has no halting configuration and no push
// breaks the language. Soundness rests on: the start configuration is in the set; every step from a configuration in
// the set leads to configurations in the set (pops range over all DFA predecessors that are reachable from the start
// state of the DFA); halting configurations are not in it.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <unordered_map>
#include <deque>
#include <cstdint>
#include <string>
#include <array>
using namespace std;

static int NS[6][2], WR[6][2], MV[6][2];
static int K, W, k;

static int lastwhy = 0; static uint32_t lastgram = 0;
static const char *WHY[] = {"", "k-gram not seen", "two adjacent 0s", "even run", "1-run shorter than 3"};
struct Side {
  int M; bool exfirst;
  vector<char> gram;  // allowed k-grams (bit j = j-th cell read, oldest first)
  // abstract DFA state: blank flag, z (cells since first 1, capped at M+1), hist (last k-1 cells), b, par, ex
  bool single0 = false, min3 = false;  // single 0s only (outside the blank); completed 1-runs of length >= 3 (outside exempt runs)
  struct S { uint8_t blank, z; uint16_t hist; uint8_t b, par, ex, sh; bool operator<(const S &o) const { return memcmp(this, &o, sizeof(S)) < 0; } };
  vector<S> st; map<S, int> id; vector<array<int, 2>> d; vector<vector<pair<int, int>>> pre;
  int get(const S &s) { auto it = id.find(s); if (it != id.end()) return it->second; int n = st.size(); st.push_back(s); id[s] = n; d.push_back({-2, -2}); return n; }
  int step(const S &s, int c, S &o) {
    uint16_t mask = (1u << (k - 1)) - 1;
    uint32_t g = ((uint32_t)s.hist << 1 | c) & ((1u << k) - 1);
    if (!gram[g]) { lastwhy = 1; lastgram = g; return -1; }
    o = s; o.hist = g & mask;
    if (s.blank) {
      if (c == 0) return 0;
      o.blank = 0; o.z = 1; o.b = 1; o.par = 0; o.sh = 1; o.ex = (M > 0) || exfirst; return 0;
    }
    if (o.z <= M) o.z++;
    if (single0 && c == 0 && s.b == 0) { lastwhy = 2; return -1; }
    if (c == s.b) { o.sh = (s.sh && s.par == 0) ? 1 : 0; o.par ^= 1; return 0; }
    if (!s.ex && s.par == 1 && (s.b == 0 || !getenv("ZERO_ONLY"))) { lastwhy = 3; return -1; }
    if (min3 && !s.ex && s.b == 1 && s.sh) { lastwhy = 4; return -1; }
    o.b = c; o.par = 0; o.sh = 1; o.ex = (o.z <= M);
    return 0;
  }
  void build() {
    S s0{1, 0, 0, 0, 0, 0, 0}; get(s0);
    for (size_t i = 0; i < st.size(); i++) for (int c = 0; c < 2; c++) { S o; int r = step(st[i], c, o); d[i][c] = r < 0 ? -1 : get(o); }
    pre.assign(st.size(), {});
    for (size_t i = 0; i < st.size(); i++) for (int c = 0; c < 2; c++) if (d[i][c] >= 0) pre[d[i][c]].push_back({(int)i, c});
  }
};

int main(int argc, char **argv) {
  const char *s = argv[1];
  for (int q = 0; q < 6; q++) for (int y = 0; y < 2; y++) {
    const char *p = s + q * 7 + y * 3;
    if (p[2] == '-') { NS[q][y] = -1; continue; }
    WR[q][y] = p[0] - '0'; MV[q][y] = p[1] == 'R' ? 1 : -1; NS[q][y] = p[2] - 'A';
  }
  K = atoi(argv[2]); k = atoi(argv[3]); int ML = atoi(argv[4]), MR = atoi(argv[5]); long long LEARN = atoll(argv[6]);
  long long T = argc > 7 ? atoll(argv[7]) : 0; long long maxcfg = argc > 8 ? atoll(argv[8]) : 100000000;
  W = 2 * K + 1;
  Side L, R; L.M = ML; R.M = MR;
  R.single0 = getenv("RSINGLE") != nullptr; L.min3 = getenv("LMIN3") != nullptr; L.exfirst = getenv("EXEMPT_FIRST_LEFT") != nullptr; R.exfirst = false;
  L.gram.assign(1 << k, 0); R.gram.assign(1 << k, 0);
  // learn k-grams from the real run, beyond the window on each side
  {
    int SZ = 1 << 23; vector<uint8_t> t(SZ, 0); long long h = SZ / 2, lo = h, hi = h; int q = 0;
    for (long long i = 0; i < LEARN; i++) {
      int y = t[h]; int ns = NS[q][y]; if (ns < 0) { printf("halts during learning at %lld\n", i); return 1; }
      t[h] = WR[q][y]; h += MV[q][y]; q = ns; if (h < lo) lo = h; if (h > hi) hi = h;
      // left: cells lo-k .. h-K-1 read left to right; right: cells hi+k .. h+K+1 read right to left
      // whole sides every 4096 steps; the k-grams next to the window (which change every step) at every step
      bool full = (i % 4096 == 0);
      long long l0 = full ? lo - k : max(lo - k, h - K - 3 * k);
      uint32_t g = 0;
      for (long long x = l0; x < h - K; x++) { g = ((g << 1) | t[x]) & ((1u << k) - 1); if (x >= lo - 1 && x >= l0 + k - 1) L.gram[g] = 1; }
      long long r0 = full ? hi + k : min(hi + k, h + K + 3 * k);
      g = 0;
      for (long long x = r0; x > h + K; x--) { g = ((g << 1) | t[x]) & ((1u << k) - 1); if (x <= hi + 1 && x <= r0 - k + 1) R.gram[g] = 1; }
    }
  }
  L.gram[0] = 1; R.gram[0] = 1;
  int ngL = 0, ngR = 0; for (int g = 0; g < (1 << k); g++) { ngL += L.gram[g]; ngR += R.gram[g]; }
  L.build(); R.build();
  printf("k-grams: left %d, right %d; DFA states: left %zu, right %zu\n", ngL, ngR, L.st.size(), R.st.size());
  struct Cfg { uint8_t q; uint32_t win; int32_t sl, sr; };
  auto key = [](const Cfg &c) { return ((uint64_t)c.q << 60) ^ ((uint64_t)(uint32_t)c.sl << 40) ^ ((uint64_t)(uint32_t)c.sr << 22) ^ c.win; };
  // exact key collisions avoided by storing full tuples
  struct H { size_t operator()(const array<uint32_t, 4> &a) const { return a[0] * 1000003u ^ a[1] * 9176u ^ a[2] * 2654435761u ^ a[3]; } };
  unordered_map<array<uint32_t, 4>, array<uint32_t, 4>, H> par;
  auto A = [](const Cfg &c) { return array<uint32_t, 4>{c.q, c.win, (uint32_t)c.sl, (uint32_t)c.sr}; };
  (void)key;
  Cfg c0{0, 0, 0, 0};
  if (T > 0) {
    int SZ = 1 << 23; vector<uint8_t> t(SZ, 0); long long h = SZ / 2, lo = h, hi = h; int q = 0;
    for (long long i = 0; i < T; i++) { int y = t[h]; int ns = NS[q][y]; if (ns < 0) { printf("halts at %lld\n", i); return 1; } t[h] = WR[q][y]; h += MV[q][y]; q = ns; if (h < lo) lo = h; if (h > hi) hi = h; }
    int sl = 0; for (long long x = lo - k; x < h - K; x++) { sl = L.d[sl][t[x]]; if (sl < 0) { printf("seed: left side not in the language\n"); return 2; } }
    int sr = 0; for (long long x = hi + k; x > h + K; x--) { sr = R.d[sr][t[x]]; if (sr < 0) { printf("seed: right side not in the language\n"); return 2; } }
    uint32_t w = 0; for (int j = 0; j < W; j++) w |= (uint32_t)t[h - K + j] << j;
    c0 = Cfg{(uint8_t)q, w, sl, sr};
    printf("seeded at step %lld\n", T);
  }
  deque<Cfg> Q; par[A(c0)] = {~0u, 0, 0, 0}; Q.push_back(c0);
  auto report = [&](const Cfg &c, const char *what) {
    printf("%s\n", what);
    vector<array<uint32_t, 4>> path; auto x = A(c);
    while (x[0] != ~0u && path.size() < 40) { path.push_back(x); x = par[x]; }
    for (int i = (int)path.size() - 1; i >= 0; i--) {
      auto &p = path[i]; printf("  %c sL=%u [", 'A' + p[0], p[2]);
      for (int j = 0; j < W; j++) { if (j == K) putchar('<'); putchar('0' + ((p[1] >> j) & 1)); if (j == K) putchar('>'); }
      printf("] sR=%u\n", p[3]);
    }
    printf("configs %zu\n", par.size());
  };
  while (!Q.empty()) {
    Cfg c = Q.front(); Q.pop_front();
    if ((long long)par.size() > maxcfg) { printf("LIMIT %zu configurations\n", par.size()); return 3; }
    int y = (c.win >> K) & 1; int ns = NS[c.q][y];
    if (ns < 0) { report(c, "HALT reachable in the abstraction"); return 1; }
    uint32_t w = (c.win & ~(1u << K)) | ((uint32_t)WR[c.q][y] << K);
    vector<Cfg> nx;
    if (MV[c.q][y] > 0) {
      int a = L.d[c.sl][w & 1]; if (a < 0) { Side::S o; L.step(L.st[c.sl], w & 1, o); report(c, "VIOLATION: left side leaves the language"); printf("reason: %s", WHY[lastwhy]); if (lastwhy == 1) { printf(" (k-gram, oldest cell first: "); for (int j = k - 1; j >= 0; j--) putchar(48 + ((lastgram >> j) & 1)); printf(")"); } printf("\n"); return 2; }
      for (auto [st, cc] : R.pre[c.sr]) nx.push_back(Cfg{(uint8_t)ns, (w >> 1) | ((uint32_t)cc << (W - 1)), a, st});
    } else {
      int a = R.d[c.sr][(w >> (W - 1)) & 1]; if (a < 0) { Side::S o; R.step(R.st[c.sr], (w >> (W - 1)) & 1, o); report(c, "VIOLATION: right side leaves the language"); printf("reason: %s", WHY[lastwhy]); if (lastwhy == 1) { printf(" (k-gram, oldest cell first: "); for (int j = k - 1; j >= 0; j--) putchar(48 + ((lastgram >> j) & 1)); printf(")"); } printf("\n"); return 2; }
      for (auto [st, cc] : L.pre[c.sl]) nx.push_back(Cfg{(uint8_t)ns, ((w << 1) & ((1u << W) - 1)) | (uint32_t)cc, st, a});
    }
    for (auto &d : nx) { auto kk = A(d); if (!par.count(kk)) { par[kk] = A(c); Q.push_back(d); } }
  }
  printf("CLOSED: %zu configurations, no halt, no violation\nresult NONHALT\n", par.size());
  return 0;
}
