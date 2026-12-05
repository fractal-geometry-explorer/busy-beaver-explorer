// oddruns_ctl: closed-set search for a machine whose tape, away from the head, has only runs of odd length.
//
// usage: oddruns_ctl MACHINE K M [MAXCFG] [ZONEWORDS] [T]
//   T (optional): start the search from the real configuration after T steps from blank tape (the first T steps are
//   simulated exactly, and must not halt), instead of from the blank tape.
//   ZONEWORDS (optional, comma-separated, all of one length, each ending in 1): the right end zone is exactly one of
//   these words (read left to right, followed by the blank tape) instead of any word of up to M cells.
// Env LMIN3=1: on the left of the window every completed run of 1s (outside the exempt first block) has length >= 3.
// Env RSINGLE=1: on the right of the window every 0-run outside the zone is a single 0 (a stronger language).
//   ZONEWORDS = "nd": the zone is any word of up to M cells with no two adjacent 0s (single 0s only).
//
// Abstract configuration: (state, exact window of 2K+1 cells with the head in the middle, sL, sR).
// sL is the state of a DFA reading the cells left of the window from the far left towards the head; sR the same for
// the cells right of the window, read from the far right towards the head. Both DFAs accept
//     0^inf  Z  R1 R2 ... Rn  (partial last run)
// where every completed run Ri of equal cells has odd length, and Z is a free zone: on the left Z is empty (ML = 0),
// on the right it is any word of up to M cells starting at the first 1 from the far end (the right end of the tape
// is rebuilt by the sweeps and is not run-parity clean). A run that straddles Z's inner boundary is exempt, and so is
// the first run of 1s after the blank on the left (the left block of 1RB0RF_..., whose length changes at the end).
//
// Head moves push the window's outer cell into one DFA (deterministic) and pop a cell from the other (all
// predecessors (s', c) with delta(s', c) = s). A push that completes an even run is a VIOLATION: the language is not
// closed. A configuration whose state has no transition on the symbol under the head is a HALT.
// If neither occurs, the reachable abstract set is closed, contains the blank start, and has no halting configuration:
// the machine never halts from blank tape.
//
// Prints the search size and, on failure, the abstract path that leads to it.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <string>
#include <deque>
#include <cstdint>
using namespace std;

static int NS[6][2], WR[6][2], MV[6][2];
static int K, W, M;

// DFA states: 0 = Z0 (in the infinite zero run). 1..2M = free zone with k cells read (k=1..M) and last bit b:
// id = 1 + 2(k-1) + b. Then parity states: base + (b*2 + par)*2 + ex, par 0 = odd length so far, 1 = even;
// ex = run is exempt. DEAD = -1.
static int NZ, NSTATE;
static vector<string> ZW; static int TR[4096][2], TLEAF[4096], TDEPTH[4096], NT = 0, TBASE = 0;  // trie over reversed zone words
static int zone(int k, int b) { return 1 + 2 * (k - 1) + b; }
static int pst(int b, int par, int ex, int sh = 1) { return NZ + ((b * 2 + par) * 2 + ex) * 2 + sh; }
static bool LMIN3 = getenv("LMIN3") != nullptr;  // left side: every completed run of 1s has length >= 3
static bool NODOUBLE = false;
static bool RSINGLE = getenv("RSINGLE") != nullptr;  // right side: every 0-run outside the zone has length 1
static int delta(int s, int c, int mzone) {
  if (mzone > 0 && NODOUBLE && s > 0 && s < NZ) {
    int k = (s - 1) / 2 + 1, b = (s - 1) % 2;
    if (b == 0 && c == 0) return -1;
    if (k + 1 < mzone) return zone(k + 1, c);
    return pst(c, 0, 1, c == b);
  }
  if (mzone > 0 && !ZW.empty()) {
    if (s == 0) { if (c == 0) return 0; int n = TR[0][1]; return n < 0 ? -1 : TBASE + n; }
    if (s >= TBASE && s < NZ) {
      int node = s - TBASE;
      if (TLEAF[node] >= 0) { int lb = ZW[TLEAF[node]][0] - '0'; return pst(c, 0, c == lb); }
      int n = TR[node][c]; if (n < 0) return -1; return TBASE + n;
    }
  }
  if (s == 0) {
    if (c == 0) return 0;
    if (mzone > 0) return mzone == 1 ? pst(1, 0, 1) : zone(1, 1);
    return pst(1, 0, 1);  // the first 1-run touches nothing odd-checked on its left: Z0 run is infinite; check it
  }
  if (s < NZ) {
    int k = (s - 1) / 2 + 1;
    if (k + 1 < mzone) return zone(k + 1, c);
    return pst(c, 0, 1);  // run starting at or straddling the zone boundary is exempt
  }
  int r = s - NZ; int sh = r & 1; int ex = (r >> 1) & 1; int par = (r >> 2) & 1; int b = r >> 3;
  if (RSINGLE && mzone > 0 && b == 0 && c == 0) return -1;  // also inside exempt runs
  if (c == b) return pst(b, par ^ 1, ex, (sh && par == 0) ? 1 : 0);  // len 1 -> 2 keeps sh; len 2 -> 3 clears it
  if (!ex && par == 1) return -1;  // completed run of even length
  if (LMIN3 && mzone == 0 && !ex && b == 1 && sh) return -1;  // completed run of 1s shorter than 3 on the left
  return pst(c, 0, 0);
}

struct Cfg { uint8_t q; uint64_t win; int16_t sl, sr; };
struct Key { uint64_t a, b; bool operator==(const Key &o) const { return a == o.a && b == o.b; } };
struct KH { size_t operator()(const Key &k) const { return k.a * 0x9E3779B97F4A7C15ULL ^ (k.b + (k.b << 7)); } };
static Key key(const Cfg &c) { return Key{c.win, ((uint64_t)c.q << 32) | ((uint64_t)(uint16_t)c.sl << 16) | (uint16_t)c.sr}; }
static Cfg unkey(const Key &k) { return Cfg{(uint8_t)(k.b >> 32), k.a, (int16_t)((k.b >> 16) & 0xffff), (int16_t)(k.b & 0xffff)}; }

int main(int argc, char **argv) {
  const char *s = argv[1];
  for (int q = 0; q < 6; q++) for (int y = 0; y < 2; y++) {
    const char *p = s + q * 7 + y * 3;
    if (p[2] == '-') { NS[q][y] = -1; continue; }
    WR[q][y] = p[0] - '0'; MV[q][y] = p[1] == 'R' ? 1 : -1; NS[q][y] = p[2] - 'A';
  }
  K = atoi(argv[2]); M = atoi(argv[3]); long long maxcfg = argc > 4 ? atoll(argv[4]) : 50000000;
  W = 2 * K + 1; if (W > 63) { fprintf(stderr, "K too big\n"); return 1; }
  NZ = 1 + 2 * (M > 0 ? M : 1);
  if (argc > 5 && string(argv[5]) == "nd") NODOUBLE = true;
  else if (argc > 5) {
    string a = argv[5]; size_t i = 0;
    while (i < a.size()) { size_t j = a.find(',', i); if (j == string::npos) j = a.size(); ZW.push_back(a.substr(i, j - i)); i = j + 1; }
    memset(TR, -1, sizeof TR); memset(TLEAF, -1, sizeof TLEAF); NT = 1;
    for (size_t w = 0; w < ZW.size(); w++) { int node = 0; const string &z = ZW[w];
      for (int k = (int)z.size() - 1; k >= 0; k--) { int c = z[k] - '0'; if (TR[node][c] < 0) TR[node][c] = NT++; node = TR[node][c]; }
      TLEAF[node] = w; }
    TBASE = 1; NZ = TBASE + NT;
  }
  NSTATE = NZ + 16;
  // left DFA has no zone; right DFA has zone M
  vector<vector<pair<int,int>>> preL(NSTATE), preR(NSTATE);
  for (int st = 0; st < NSTATE; st++) for (int c = 0; c < 2; c++) {
    int a = delta(st, c, 0); if (a >= 0) preL[a].push_back({st, c});
    int b = delta(st, c, M); if (b >= 0) preR[b].push_back({st, c});
  }
  // states reachable from 0 (so predecessors are real)
  auto reach = [&](int mz) { vector<char> r(NSTATE, 0); r[0] = 1; bool ch = true;
    while (ch) { ch = false; for (int st = 0; st < NSTATE; st++) if (r[st]) for (int c = 0; c < 2; c++) { int a = delta(st, c, mz); if (a >= 0 && !r[a]) { r[a] = 1; ch = true; } } }
    return r; };
  vector<char> rL = reach(0), rR = reach(M);
  unordered_map<Key, Key, KH> par;  // config -> parent
  const Key NONE{~0ULL, ~0ULL};
  deque<Cfg> Q;
  Cfg c0{0, 0, 0, 0};
  long long T = argc > 6 ? atoll(argv[6]) : 0;
  if (T > 0) {
    int SZ = 1 << 22; vector<uint8_t> t(SZ, 0); long long h = SZ / 2, lo = h, hi = h; int q = 0;
    for (long long i = 0; i < T; i++) { int y = t[h]; int ns = NS[q][y]; if (ns < 0) { printf("halts at step %lld\n", i); return 1; }
      t[h] = WR[q][y]; h += MV[q][y]; q = ns; if (h < lo) lo = h; if (h > hi) hi = h; }
    int sl = 0; for (long long x = lo - 2; x < h - K; x++) { sl = delta(sl, t[x], 0); if (sl < 0) { printf("seed: left side not in the language\n"); return 2; } }
    int sr = 0; for (long long x = hi + 2; x > h + K; x--) { sr = delta(sr, t[x], M); if (sr < 0) { printf("seed: right side not in the language\n"); return 2; } }
    uint64_t w = 0; for (int j = 0; j < W; j++) w |= (uint64_t)t[h - K + j] << j;
    c0 = Cfg{(uint8_t)q, w, (int16_t)sl, (int16_t)sr};
    printf("seeded at step %lld, width %lld\n", T, hi - lo + 1);
  }
  par[key(c0)] = NONE; Q.push_back(c0);
  auto report = [&](const Cfg &c, const char *what) {
    printf("%s\n", what);
    Key k = key(c); int n = 0;
    vector<Key> path;
    while (!(k == NONE) && n < 60) { path.push_back(k); k = par[k]; n++; }
    for (int i = (int)path.size() - 1; i >= 0; i--) {
      Cfg x = unkey(path[i]);
      printf("  %c sL=%d [", 'A' + x.q, x.sl);
      for (int j = 0; j < W; j++) { if (j == K) putchar('<'); putchar('0' + ((x.win >> j) & 1)); if (j == K) putchar('>'); }
      printf("] sR=%d\n", x.sr);
    }
  };
  long long n = 0;
  while (!Q.empty()) {
    Cfg c = Q.front(); Q.pop_front(); n++;
    if ((long long)par.size() > maxcfg) { printf("LIMIT %zu configurations\n", par.size()); return 3; }
    int y = (c.win >> K) & 1;
    int ns = NS[c.q][y];
    if (ns < 0) { report(c, "HALT reachable in the abstraction"); printf("configs %zu\n", par.size()); return 1; }
    uint64_t w = c.win & ~(1ULL << K); w |= (uint64_t)WR[c.q][y] << K;
    vector<Cfg> nxt;
    if (MV[c.q][y] > 0) {  // head moves right: cell 0 pushed to left, new cell W-1 popped from right
      int a = delta(c.sl, w & 1, 0);
      if (a < 0) { report(c, "VIOLATION: even run pushed left"); printf("configs %zu\n", par.size()); return 2; }
      for (auto [st, cc] : preR[c.sr]) if (rR[st]) nxt.push_back(Cfg{(uint8_t)ns, (w >> 1) | ((uint64_t)cc << (W - 1)), (int16_t)a, (int16_t)st});
    } else {
      int a = delta(c.sr, (w >> (W - 1)) & 1, M);
      if (a < 0) { report(c, "VIOLATION: even run pushed right"); printf("configs %zu\n", par.size()); return 2; }
      for (auto [st, cc] : preL[c.sl]) if (rL[st]) nxt.push_back(Cfg{(uint8_t)ns, ((w << 1) & ((1ULL << W) - 1)) | (uint64_t)cc, (int16_t)st, (int16_t)a});
    }
    for (auto &d : nxt) { Key k = key(d); if (!par.count(k)) { par[k] = key(c); Q.push_back(d); } }
  }
  printf("CLOSED: %zu configurations, no halt, no violation\nresult NONHALT\n", par.size());
  return 0;
}
