// Fast exact rule simulator of 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---
//
// Tape = 0^inf  B_1 ... B_n (01)^x  [B>]  R 0^inf   with blocks B = 00 (10)^a 1^m, written (a,m).
// R is a stack of tokens: zero run, one run, run of the word G = 10101011.
// Every rule is an exact run of the machine; `steps` counts machine steps.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <chrono>
#include <random>
#include <string>
typedef unsigned long long u64; typedef unsigned u32;
struct Bl { u32 a, m; };
static std::vector<Bl> L; static std::vector<u64> R; static u64 sfx, steps, pops, expo[4], jw[4];
enum { Z = 0, O = 1, G = 2 };
static inline void put(int ty, u64 n) { if (!n) return; if (R.empty()) { if (ty == Z) return; } else if ((int)(R.back() & 3) == ty) { R.back() += n << 2; return; } R.push_back(n << 2 | ty); }
static void bits(const char *s) { for (int i = (int)strlen(s) - 1; i >= 0; i--) put(s[i] == '1' ? O : Z, 1); }
static void take1() { if (R.empty()) return; if ((R.back() & 3) == G) { u64 n = R.back() >> 2; R.pop_back(); put(G, n - 1); bits("0101011"); return; } R.back() -= 4; if (!(R.back() >> 2)) R.pop_back(); }
static int bit() { return !R.empty() && (R.back() & 3) != Z; }
static inline void inc() { if (L.empty()) L.push_back({0, 1}); else L.back().m++; }
static void enter() { // A enters the last block from the right
  Bl b = L.back(); L.pop_back(); put(O, 1); put(Z, b.m - 1); inc(); pops++;
  if (b.a) { L.push_back({b.a - 1, 1}); steps += b.m + 4ull * b.a + 5; } else { put(Z, 1); steps += b.m + 2; } }
static int slow() { // one rule, 1 = halt, >1 = shape not covered
  Bl &t = L.back(); bool fresh = !sfx && t.m == 1;
  if (bit()) { take1();
    if (!bit()) { take1(); steps += 2; if (fresh) t.a++; else sfx++; return 0; }
    take1(); // 11
    steps += 3 + 2 * sfx; bits("01"); for (; sfx; sfx--) bits("01"); enter(); return 0; }
  u64 n = R.empty() ? 1000 : R.back() >> 2;
  if (n == 1) { u64 s = R.back(); R.pop_back(); u64 k = R.back(); if ((k & 3) == O && (k >> 2) >= 2) { R.push_back(s); return 1; }
    if (sfx) { R.push_back(s); return 2; } take1(); take1(); L.push_back({0, 1}); steps += 5; return 0; }
  if (n == 2) { R.pop_back(); steps += 4; if (fresh) t.a++; else sfx++; return 0; }
  if (!R.empty()) { R.back() -= 12; if (!(R.back() >> 2)) R.pop_back(); }
  if (fresh) { u32 j = t.a;
    if (j >= 2) { L.pop_back(); inc(); L.push_back({j - 2, 3}); L.push_back({0, 1}); put(O, 1); steps += 4ull * j + 40; return 0; }
    L.pop_back();
    if (j == 1) { inc(); bits("0101011"); steps += 27; enter(); return 0; }
    if (L.empty()) { L.push_back({0, 1}); bits("1111"); steps += 7; return 0; }
    bits("010111"); steps += 12; enter(); return 0; }
  if (!sfx) { expo[t.m & 3]++; jw[(t.m - (t.a ? 2 : 1)) & 3]++; t.m--; bits("1111"); steps += 6; enter(); return 0; }
  steps += 7; if (--sfx) return 3; t.m++; bits("1111"); return 0; }
static int run(u64 limit) { // fast path for the regular rules, falls back to slow()
  for (;; ) { if (!limit--) return 0;
    size_t n = L.size(); u64 r;
    if (sfx || n < 3 || L[n - 1].m != 1 || R.empty()) { int e = slow(); if (e) return e; continue; }
    u32 j = L[n - 1].a; r = R.back();
    if ((r & 3) == G) { u64 c = r >> 2; R.pop_back(); Bl &q = L[n - 2]; u64 k = c - 1;
      steps += k * (8ull * j + 52) + 12 * k * (k ? k - 1 : 0); j += 3 * k; q.m += 2 * k;
      j += 3; q.m++; steps += 6 + 4ull * j + 11;                       // 10 10 10 11 -> one 1 left over
      if (R.empty()) { j++; steps += 2; }
      else if ((R.back() & 3) == Z) { j++; steps += 2; R.back() -= 4; if (!(R.back() >> 2)) R.pop_back(); }
      else { q.m++; steps += 4ull * j + 11; }
      L[n - 1].a = j; continue; }
    if ((r & 3) == Z && (r >> 2) >= 3) { u64 z = r >> 2;
      if (j >= 2) { L[n - 2].m++; steps += 4ull * j + 40;
        if (z > 3) { L[n - 1] = {j - 2, 3}; L.push_back({1, 1}); steps += 2; if (z > 4) R.back() = (z - 4) << 2; else R.pop_back(); }
        else { L[n - 1] = {j - 2, 4}; L.push_back({0, 1}); steps += 11; R.pop_back(); }
        continue; }
      Bl b = L[n - 2];
      if (j == 1 && b.a) { // carry: (y,q)(1,1) | 000 w  ->  +1 (y-1,1) | 0^q G w
        steps += 27 + b.m + 1 + 4ull * b.a + 5; pops++; if (z > 3) R.back() = (z - 3) << 2; else R.pop_back();
        put(G, 1); put(Z, b.m); L.pop_back(); L[n - 3].m++; L[n - 2] = {b.a - 1, 1}; continue; } }
    int e = slow(); if (e) return e; } }
static u64 cells() { u64 c = 0; for (auto &b : L) c += 2 + 2ull * b.a + b.m; for (u64 r : R) c += (r >> 2) * ((r & 3) == G ? 8 : 1); return c; }

static int load(const char *p) { FILE *f = fopen(p, "rb"); if (!f) return 0; u64 h[13]; if (fread(h, 8, 13, f) != 13) return -1;
  L.resize(h[0]); R.resize(h[1]); sfx = h[2]; steps = h[3]; pops = h[4]; for (int i = 0; i < 4; i++) expo[i] = h[5 + i], jw[i] = h[9 + i];
  if (fread(L.data(), sizeof(Bl), h[0], f) != h[0] || fread(R.data(), 8, h[1], f) != h[1]) return -1; fclose(f); return 1; }
static int save(const char *p) { char tmp[4096]; snprintf(tmp, sizeof tmp, "%s.tmp", p); FILE *f = fopen(tmp, "wb"); if (!f) return -1;
  u64 h[13] = {L.size(), R.size(), sfx, steps, pops}; for (int i = 0; i < 4; i++) h[5 + i] = expo[i], h[9 + i] = jw[i];
  fwrite(h, 8, 13, f); fwrite(L.data(), sizeof(Bl), L.size(), f); fwrite(R.data(), 8, R.size(), f); if (fclose(f)) return -1; return rename(tmp, p); }
static void report(FILE *o, int e) { fprintf(o, "%s steps %llu cells %llu blocks %zu exposed(m mod 4) %llu %llu %llu %llu, 1^5 written with gap mod 4 = 0..3: %llu %llu %llu %llu\n", e == 1 ? "HALT" : e ? "UNCOVERED" : "running",
  steps, cells(), L.size(), expo[0], expo[1], expo[2], expo[3], jw[0], jw[1], jw[2], jw[3]); }
// --tape: the state as one line "steps, cells left of the head, tape", to compare with a direct run
static void tape() { std::string t; for (auto &b : L) { t += "00"; for (u32 i = 0; i < b.a; i++) t += "10"; t.append(b.m, '1'); } for (u64 i = 0; i < sfx; i++) t += "01";
  size_t h = t.size(), f = t.find('1'); for (size_t i = R.size(); i-- > 0;) for (u64 k = R[i] >> 2; k--;) t += (R[i] & 3) == G ? "10101011" : (R[i] & 3) == O ? "1" : "0";
  printf("%llu %zu %s\n", steps, h - f, t.substr(f, t.find_last_of('1') - f + 1).c_str()); }
// --survive SEED STARTS MAXSTEPS: random short words around the head, B reading; halts per decade of steps
static void survive(u64 seed, u64 n, u64 maxs) { std::mt19937_64 g(seed); u64 H[21] = {}, A[21] = {}, other = 0;
  while (n--) { L.clear(); R.clear(); sfx = 0; steps = 1; for (int i = 1 + g() % 4; i--;) L.push_back({(u32)(g() % 6), (u32)(1 + g() % 8)}); L.push_back({(u32)(g() % 5), 1});
    for (int i = g() % 24; i--;) put(g() & 1 ? O : Z, 1);
    int e = 0; while (!e && steps < maxs) e = run(steps < 1000000 ? 100 : 1000000); int d = 0; for (u64 s = steps; s >= 10; s /= 10) d++;
    if (e > 1) { other++; continue; } for (int i = 0; i < d; i++) A[i]++; if (e) H[d]++; else A[d]++; }
  for (int d = 0; d < 21; d++) if (H[d] + A[d]) printf("steps 1e%d to 1e%d: %llu halt, %llu go on\n", d, d + 1, H[d], A[d]); printf("shape not covered: %llu\n", other); }
// usage: rulesim TARGET_STEPS [STATEFILE]   default STATEFILE: $LR_CKPT/state (checkpoint every 4 minutes)
//        rulesim --tape STATEFILE | --survive SEED STARTS MAXSTEPS
//        rulesim --check                    load the state and run a little further without saving
int main(int c, char **v) {
  if (c > 2 && !strcmp(v[1], "--tape")) { if (load(v[2]) != 1) return 9; tape(); return 0; }
  if (c > 4 && !strcmp(v[1], "--survive")) { survive(atoll(v[2]), atoll(v[3]), (u64)atof(v[4])); return 0; }
  const char *d = getenv("LR_CKPT"); char p[4096], q[4096]; snprintf(p, sizeof p, "%s", c > 2 ? v[2] : "state"); q[0] = 0;
  if (c < 3 && d) { snprintf(p, sizeof p, "%s/state", d); snprintf(q, sizeof q, "%s/PROGRESS", d); }
  bool check = !strcmp(v[1], "--check"); u64 target = check ? ~0ull : (u64)atof(v[1]); L.reserve(1 << 20); R.reserve(1 << 20);
  int g = load(p); if (g < 0) return 9; if (!g) { if (check) return 0; L.push_back({0, 1}); steps = 1; }
  auto now = [] { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); };
  double last = now(); int e = 0;
  if (check) { e = run(50000000); report(stdout, e); return e > 1 ? 9 : 0; }
  while (!e && steps < target) { e = run(target < 100000000000ull ? 1000 : 50000000);
    if (e || steps >= target || now() - last > 240) { last = now(); if (save(p)) return 8;
      if (q[0]) { char t[4200]; snprintf(t, sizeof t, "%s.tmp", q); FILE *o = fopen(t, "w"); report(o, e); fclose(o); rename(t, q); } } }
  report(stdout, e); return e > 1 ? e : 0; }
