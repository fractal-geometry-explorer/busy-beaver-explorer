// acps: n-gram closed position set with annotated cells for 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA, seeded from
// the real configuration at step T.  It has not closed for any variant tried (README, "What the halt needs").
// usage: acps N VARIANT T [TREAL [MAXCONF [SHOWFROM SHOWTO]]]      env: MODL, MD, FUZZ, FUZZSTEPS
//   variants: 0 plain n-grams; 2 left run length mod MODL; 3 right H, left (run length mod MODL, bit before the run's
//   0); 4 also right run length mod 4; 6 H and distance to the end of the non-blank tape mod MD on both sides; 7 = 3 + 6.
//   H on a right cell: state F standing on it would walk to a 1 and not to 0 0 0.
//   On HALT it prints the derivation from step SHOWFROM to SHOWTO, each step marked real if its window occurs in the
//   real run from step T to T + TREAL (or in FUZZ runs from random words with a clock).
// A cell is (bit, annotation); the annotation is a function of the tape beyond the cell (left cells: of the cells
// further left; right cells: of the cells further right), computed when the head leaves the cell, so it is exact.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <string>
using namespace std;
typedef unsigned __int128 u128; typedef uint64_t u64; typedef uint8_t u8;
static const char *MS = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA";
static int NS[6][2], WR[6][2], MV[6][2];
static int N, VAR;
static inline u8 cell(u128 w, int i) { return (u8)(w >> (8 * i)); }
#define BIT(c) ((c) & 1)
#define ANN(c) ((c) >> 1)
// ---- annotations ----
static int MODL = 4, MD = 4;
static u8 annL(int w, u128 L) {   // returns full cell
  u8 p = cell(L, 0); int a = 0;
  switch (VAR) {
    case 0: a = 0; break;
    case 2: a = w ? (BIT(p) ? (ANN(p) % MODL) + 1 : 1) : 0; break;                    // run length mod MODL (1..MODL)
    case 3: case 4: case 5: case 7: {  // 0-cell: bit before; 1-cell: (run mod MODL) * 2 + (bit before the 0 that starts the run)
      if (!w) a = BIT(p);
      else if (BIT(p)) a = ((((ANN(p) >> 1) + 1) % MODL) << 1) | (ANN(p) & 1);
      else a = (1 << 1) | (ANN(p) & 1);
      break; }
  }
  if (VAR >= 6) {   // bit0 of d-part: still in the blank zone; then distance to the far end of the non-blank tape mod MD
    int pa = ANN(p), pin = !((VAR == 6 ? pa : pa >> 3) & 1), pd = (VAR == 6 ? pa >> 1 : pa >> 4);
    int in = pin && !w, d = in ? 0 : (pin ? 1 % MD : (pd + 1) % MD);
    int dpart = in ? 0 : ((d << 1) | 1);
    a = VAR == 6 ? dpart : ((a & 7) | (dpart << 3));
  }
  return (u8)((a << 1) | w);
}
static u8 annR(int w, u128 R) {
  u8 x1 = cell(R, 0), x2 = cell(R, 1), x3 = cell(R, 2); int a = 0;
  switch (VAR) {
    case 0: a = 0; break;
    default: {  // H: F standing on this cell walks to a 1
      int H; if (w) H = 1; else if (BIT(x1)) H = ANN(x2) & 1; else if (BIT(x2)) H = ANN(x3) & 1; else H = 0;
      a = H;
      if (VAR >= 4) {  // also for 1-cells: length of the run of 1s outward mod 4 (bits 1,2), for 0 cells: next bit outward
        if (w) a |= (BIT(x1) ? (((ANN(x1) >> 1) + 1) & 3) : 1) << 1; else a |= BIT(x1) << 1;
      }
      break; }
  }
  if (VAR >= 6) {
    int pa = ANN(x1), pin = !((pa >> 1) & 1), pd = pa >> 2;
    int in = pin && !w, d = in ? 0 : (pin ? 1 % MD : (pd + 1) % MD);
    a = in ? 0 : ((a & 1) | 2 | (d << 2));
  }
  return (u8)((a << 1) | w);
}
struct Cfg { u128 L, R; u8 q, h; bool operator==(const Cfg &o) const { return L == o.L && R == o.R && q == o.q && h == o.h; } };
static inline u64 mix(u64 x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static inline u64 h128(u128 x) { return mix((u64)x) ^ (mix((u64)(x >> 64)) * 0x9E3779B97F4A7C15ULL); }
struct CH { size_t operator()(const Cfg &c) const { return h128(c.L) * 31 + h128(c.R) * 0x100000001b3ULL + c.q * 7919 + c.h; } };
struct KH { size_t operator()(const u128 &k) const { return h128(k); } };
static u128 MASKN, MASKN1;
static void show(const Cfg &c) {
  for (int i = N - 1; i >= 0; i--) { u8 x = cell(c.L, i); printf("%d", BIT(x)); if (ANN(x)) printf("%c", 'a' + ANN(x) - 1); putchar(' '); }
  printf(" %c>%d  ", 'A' + c.q, c.h);
  for (int i = 0; i < N; i++) { u8 x = cell(c.R, i); printf("%d", BIT(x)); if (ANN(x)) printf("%c", 'a' + ANN(x) - 1); putchar(' '); }
}
int main(int argc, char **argv) {
  for (int q = 0; q < 6; q++) for (int y = 0; y < 2; y++) { const char *p = MS + q * 7 + y * 3; if (p[2] == '-') { NS[q][y] = -1; continue; } WR[q][y] = p[0] - '0'; MV[q][y] = p[1] == 'R' ? 1 : -1; NS[q][y] = p[2] - 'A'; }
  N = atoi(argv[1]); VAR = atoi(argv[2]); long long T = atoll(argv[3]); long long TREAL = argc > 4 ? atoll(argv[4]) : 0; size_t MAXC = argc > 5 ? atoll(argv[5]) : 50000000;
  int SF = argc > 6 ? atoi(argv[6]) : -1, ST = argc > 7 ? atoi(argv[7]) : -1; if (getenv("MODL")) MODL = atoi(getenv("MODL")); if (getenv("MD")) MD = atoi(getenv("MD"));
  MASKN = N == 16 ? ~(u128)0 : (((u128)1 << (8 * N)) - 1); MASKN1 = ((u128)1 << (8 * (N - 1))) - 1;
  // real run with annotated cells
  int SZ = 1 << 24; vector<u8> tl(SZ, 0), tr(SZ, 0), bit(SZ, 0); long long p = SZ / 2, lo = p, hi = p; int q = 0;
  auto winL = [&](long long x) { u128 w = 0; for (int i = N - 1; i >= 0; i--) w = (w << 8) | (u8)((tl[x - 1 - i] & 0xfe) | bit[x - 1 - i]); return w; };
  auto winR = [&](long long x) { u128 w = 0; for (int i = N - 1; i >= 0; i--) w = (w << 8) | (u8)((tr[x + 1 + i] & 0xfe) | bit[x + 1 + i]); return w; };
  unordered_set<u64> real; Cfg start{}; vector<u128> seedL, seedR;
  for (long long n = 0; n <= T + TREAL; n++) {
    if (n == T) { start = Cfg{winL(p), winR(p), (u8)q, bit[p]}; for (long long x = lo - 1; x <= p; x++) seedL.push_back(winL(x)); for (long long x = p; x <= hi + 1; x++) seedR.push_back(winR(x)); }
    if (n >= T) { Cfg c{winL(p), winR(p), (u8)q, bit[p]}; real.insert(CH()(c)); }
    int y = bit[p]; if (NS[q][y] < 0) { printf("real run halts\n"); return 1; }
    int w = WR[q][y]; bit[p] = w;
    if (MV[q][y] > 0) tl[p] = annL(w, winL(p)); else tr[p] = annR(w, winR(p));
    p += MV[q][y]; q = NS[q][y]; if (p < lo) lo = p; if (p > hi) hi = p;
  }
  if (getenv("FUZZ")) {   // more "real" windows: random words of blocks with a clock, head A on the last cell of the word
    int K = atoi(getenv("FUZZ")); long long S = getenv("FUZZSTEPS") ? atoll(getenv("FUZZSTEPS")) : 200000; srand(7);
    for (int k = 0; k < K; k++) {
      fill(bit.begin(), bit.end(), 0); fill(tl.begin(), tl.end(), 0); fill(tr.begin(), tr.end(), 0);
      long long x = SZ / 2, x0 = x; int nb = 1 + rand() % 8;
      for (int i = 0; i < nb; i++) { int r = rand() % 10, len = r < 6 ? 1 + 4 * (rand() % 4) : 1 + rand() % 13; for (int j = 0; j < len; j++) bit[x++] = 1; bit[x++] = 0; }
      x--; long long head = x - 1; int ng = rand() % 5;
      bit[x++] = 1; bit[x++] = 0; bit[x++] = 1; bit[x++] = 0; for (int g = 0; g < ng; g++) { bit[x++] = 1; bit[x++] = 1; bit[x++] = 1; bit[x++] = rand() % 2; }
      bit[x++] = 1; bit[x++] = 1; bit[x++] = 1; bit[x++] = 0; bit[x++] = 1; bit[x++] = 0; bit[x++] = 1; bit[x++] = 0;
      for (long long y = x0 - 2; y < head; y++) tl[y] = annL(bit[y], winL(y));
      for (long long y = x + 2; y > head; y--) tr[y] = annR(bit[y], winR(y));
      p = head; q = 0;
      for (long long n = 0; n < S; n++) {
        Cfg c{winL(p), winR(p), (u8)q, bit[p]}; real.insert(CH()(c));
        int y = bit[p]; if (NS[q][y] < 0) { printf("fuzz run halts\n"); return 1; }
        int w = WR[q][y]; bit[p] = w;
        if (MV[q][y] > 0) tl[p] = annL(w, winL(p)); else tr[p] = annR(w, winR(p));
        p += MV[q][y]; q = NS[q][y];
      }
    }
  }
  // closure
  vector<Cfg> cf; vector<int> par; unordered_map<Cfg, int, CH> idx;
  struct Wait { int parent; u8 q, h; u128 other; };
  unordered_map<u128, vector<u8>, KH> seenL, seenR; unordered_map<u128, vector<Wait>, KH> waitL, waitR;
  auto add = [&](const Cfg &c, int pa) { if (idx.emplace(c, (int)cf.size()).second) { cf.push_back(c); par.push_back(pa); } };
  auto has = [](vector<u8> &v, u8 x) { for (u8 y : v) if (y == x) return true; return false; };
  for (u128 g : seedL) { auto &v = seenL[g & MASKN1]; u8 f = cell(g, N - 1); if (!has(v, f)) v.push_back(f); }
  for (u128 g : seedR) { auto &v = seenR[g & MASKN1]; u8 f = cell(g, N - 1); if (!has(v, f)) v.push_back(f); }
  { auto &v = seenL[0]; if (!has(v, 0)) v.push_back(0); auto &v2 = seenR[0]; if (!has(v2, 0)) v2.push_back(0); }
  add(start, -1); int haltat = -1;
  for (size_t i = 0; i < cf.size(); i++) {
    if (cf.size() > MAXC) { printf("result LIMIT %zu\n", cf.size()); return 3; }
    Cfg c = cf[i]; int ns = NS[c.q][c.h]; if (ns < 0) { haltat = (int)i; break; }
    int w = WR[c.q][c.h];
    if (MV[c.q][c.h] > 0) {
      u8 nc = annL(w, c.L); u128 newL = ((c.L << 8) | nc) & MASKN;
      u128 key = c.L & MASKN1; u8 far = cell(c.L, N - 1); auto &v = seenL[key];
      if (!has(v, far)) { v.push_back(far); auto it = waitL.find(key); if (it != waitL.end()) { vector<Wait> ws = it->second; for (auto &x : ws) add(Cfg{key | ((u128)far << (8 * (N - 1))), x.other, x.q, x.h}, x.parent); } }
      u8 hc = cell(c.R, 0); u128 known = c.R >> 8;
      waitR[known].push_back(Wait{(int)i, (u8)ns, (u8)BIT(hc), newL});
      vector<u8> fs = seenR[known]; for (u8 f : fs) add(Cfg{newL, known | ((u128)f << (8 * (N - 1))), (u8)ns, (u8)BIT(hc)}, (int)i);
    } else {
      u8 nc = annR(w, c.R); u128 newR = ((c.R << 8) | nc) & MASKN;
      u128 key = c.R & MASKN1; u8 far = cell(c.R, N - 1); auto &v = seenR[key];
      if (!has(v, far)) { v.push_back(far); auto it = waitR.find(key); if (it != waitR.end()) { vector<Wait> ws = it->second; for (auto &x : ws) add(Cfg{x.other, key | ((u128)far << (8 * (N - 1))), x.q, x.h}, x.parent); } }
      u8 hc = cell(c.L, 0); u128 known = c.L >> 8;
      waitL[known].push_back(Wait{(int)i, (u8)ns, (u8)BIT(hc), newR});
      vector<u8> fs = seenL[known]; for (u8 f : fs) add(Cfg{known | ((u128)f << (8 * (N - 1))), newR, (u8)ns, (u8)BIT(hc)}, (int)i);
    }
  }
  if (haltat < 0) { printf("result NONHALT configs %zu (n %d variant %d seed %lld)\n", cf.size(), N, VAR, T); return 0; }
  vector<int> d; for (int i = haltat; i >= 0; i = par[i]) d.push_back(i);
  int len = d.size(), first = -1; for (int k = len - 1; k >= 0; k--) if (!real.count(CH()(cf[d[k]]))) { first = len - 1 - k; break; }
  printf("result HALT configs %zu derivation %d first-unreal %d\n", cf.size(), len, first);
  if (SF < 0) { SF = first - 4; ST = first + 8; } if (SF < 0) SF = 0;
  for (int s = SF; s < ST && s < len; s++) { const Cfg &c = cf[d[len - 1 - s]]; printf("%4d %s ", s, real.count(CH()(c)) ? "real  " : "UNREAL"); show(c); printf("\n"); }
  return 1;
}
