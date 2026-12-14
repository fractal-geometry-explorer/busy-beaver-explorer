// The hybrid run of lean/Hybrid.lean, fast: the orbit of F (lean/Chain.lean) with the machine-step fallback where F
// is stuck, for 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB (14 December 2026, brainstorm-50-dec14 item 31).
//
// * F: a transcription of lean/Chain.lean's F (checked against py/fref.py, a second transcription, and through it
//   against the machine).  Repeated sweeps (sw0, sw, odd) are applied in bulk; node and step counts are those of
//   single moves.  Step counts per rule: py/fit_steps.py (exact on 40 machine runs per rule).
// * walk, walk_end, walk_odd: not rules of F.  A node read back by the fallback in the middle of a sweep is a drain
//   next to a block at gap 0; these three moves finish the sweep (checked against the machine, py/trace_check.py).
// * Fallback (rawRun): where F is stuck, machine steps on the written-out tape, reading the configuration back as a
//   node as lean/Hybrid.lean's decode does; the run goes back to F at the first node read back where F (with walk) is
//   not stuck.  With RAWGAP=0 a read-back is tried after every step (as in Lean); by default only every N/16 steps,
//   which changes where the run re-enters, not the machine's run.  Only the top blocks of the environment are
//   written out (twice the head region and the top three blocks, or RAWBUDGET cells); the run stops if the machine
//   reaches the others.
//
// usage: g++ -O2 -o hybrid_far hybrid_far.cpp
//        ./hybrid_far TARGET_NODES [SECONDS]      far run; state in $LR_CKPT/state.txt (or ./state.txt), longrun-ready
//        ./hybrid_far --trace K kind A B g c ...  K moves from a node (environment head first), with step counts
//        ./hybrid_far --raw kind A B g c ...      the fallback alone from a node
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <ctime>
#include <cmath>
#include <map>
typedef unsigned long long u64; typedef unsigned __int128 u128;
struct Bk { u64 g, c; };
static char kind; static u64 A, B; static std::vector<Bk> env; // top = back
static u128 nodes = 0, steps = 0; static u64 moves = 0; static std::map<std::string, u128> rc;
static u64 maxA = 0, maxB = 0, maxEnv = 0, gapsMade = 0, maxGap = 0;
static std::string dir; static u128 target;
static u64 cap(u64 j){ u128 r=target-nodes; return (u128)j>r?(u64)r:j; }
struct Overflow {};
static void die(const char* m) { fprintf(stderr, "%s\n", m); if (!strcmp(m, "overflow")) throw Overflow(); exit(2); }
static u64 add(u64 a, u64 b) { u64 r = a + b; if (r < a) die("overflow"); return r; }
static u64 mul(u64 a, u64 b) { u128 r = (u128)a * b; if (r >> 64) die("overflow"); return (u64)r; }
static std::string s128(u128 x) { if (!x) return "0"; std::string s; while (x) { s = char('0' + int(x % 10)) + s; x /= 10; } return s; }
static u128 p128(const char* s) { u128 x = 0; while (*s >= '0' && *s <= '9') x = x * 10 + (*s++ - '0'); return x; }
static void canonTop(size_t k) { // only the top k elements may be non-canonical (plus the old head below them)
  size_t n = env.size(); if (k > n) k = n;
  std::vector<Bk> w(env.end() - k, env.end()); env.resize(n - k);
  for (auto& x : w) {  // deepest first
    if (!env.empty() && env.back().g == 1) { Bk y = env.back(); env.back() = { x.g, add(add(x.c, y.c), 1) }; }
    else env.push_back(x);
  }
}
static bool dry = false;
static inline void cnt(const char* r, u128 st, u128 nn = 1) { if (dry) return; rc[r] += nn; steps += st; nodes += nn; if (steps >> 126) die("overflow"); }
static void mkT(u64 n) { while (!env.empty() && env.back().g == 1) { n = add(n, add(env.back().c, 1)); env.pop_back(); } kind = 't'; A = n; B = 0; }
static const char* lastWhy = "";
static int stuck(const char* why) { lastWhy = why; return 2; }
static int walk() {  // D next to a block at gap 0: the middle of a sweep (not a rule of F; checked against the machine)
  size_t L = env.size(); Bk& h = env.back();
  if (h.c >= 1) { u64 c = h.c; cnt("walk", 4 * (u128)c, c); B = add(B, c); h.c = 0; return 0; }
  if (L == 1) { cnt("walk_end", 4); env.pop_back(); B = add(B, 1); return 0; }
  if (env[L - 2].g >= 1) { cnt("walk_end", 4); env.pop_back(); env.back().g -= 1; B = add(B, 1); return 0; }
  if (env[L - 2].c >= 2) { cnt("walk_odd", 12); env.pop_back(); env.back() = { 1, env.back().c - 2 }; B = add(B, 2); return 0; }
  return stuck("walk into 1 then gap 0 with c < 2");
}
static bool useWalk = true;
static int F() {  // 0 next, 1 halt, 2 stuck
  size_t L = env.size();
  if (kind == 'd' && L && env.back().g == 0 && useWalk) return walk();
  if (kind == 'd') {
    if (A >= 3) {
      if (L == 0) { u64 j = cap((A - 1) / 2); cnt("sw0", (u128)j * (16 + 6 * (u128)B) + 6 * (u128)j * (j - 1), j); A -= 2 * j; B = add(B, 2 * j); return 0; }
      Bk& h = env.back();
      if (h.g >= 3) { u64 j = cap(std::min((A - 1) / 2, (h.g - 1) / 2)); cnt("sw", (u128)j * (16 + 6 * (u128)B) + 6 * (u128)j * (j - 1), j); A -= 2 * j; B = add(B, 2 * j); h.g -= 2 * j; return 0; }
      if (h.g == 1) {
        if (h.c >= 2) { u64 j = cap(std::min((A - 1) / 2, h.c / 2)); cnt("odd", (u128)j * (24 + 6 * (u128)B) + 9 * (u128)j * (j - 1), j); A -= 2 * j; B = add(B, 3 * j); h.c -= 2 * j; return 0; }
        if (h.c == 1) {
          if (L == 1) { cnt("oe1n", 24 + 6 * (u128)B); env.pop_back(); A -= 2; B = add(B, 3); return 0; }
          Bk r0 = env[L - 2];
          if (r0.g >= 1) { cnt("oe1", 24 + 6 * (u128)B); env.pop_back(); A -= 2; B = add(B, 3); return 0; }
          if (L == 2) { cnt("oe1zn", 28 + 6 * (u128)B + 4 * (u128)r0.c); env.clear(); A -= 2; B = add(B, add(r0.c, 4)); return 0; }
          Bk r1 = env[L - 3];
          if (r1.g >= 1) { cnt("oe1z", 28 + 6 * (u128)B + 4 * (u128)r0.c); env.pop_back(); env.pop_back(); env.back().g -= 1; A -= 2; B = add(B, add(r0.c, 4)); return 0; }
          return stuck("oe1 then (0,c) then (0,c')");
        }
        // c == 0
        if (L == 1) { cnt("oe0n", 23 + 6 * (u128)B); env.pop_back(); kind = 'p'; A -= 2; B = add(B, 3); return 0; }
        Bk r0 = env[L - 2];
        if (r0.g >= 5) { cnt("oe0", 23 + 6 * (u128)B); env.pop_back(); env.back().g -= 5; kind = 'p'; A -= 2; B = add(B, 3); return 0; }
        if (r0.g == 3) { cnt("halt_oe0", 22 + 6 * (u128)B); return 1; }
        if (r0.g == 0 && r0.c >= 1) {
          u64 a = A - 3, b = B; env.pop_back(); env.back().c -= 1;
          if (b & 1) { cnt("oe0z_odd", 35 + 3 * (u128)A + 13 * (u128)B); env.push_back({ a + 2, add(b, 2) }); canonTop(2); kind = 'd'; A = 1; B = 0; if (!dry) { gapsMade++; if (a + 2 > maxGap) maxGap = a + 2; } }
          else { cnt("oe0z_even", 37 + 13 * (u128)B); env.push_back({ 2, add(b, 1) }); kind = 'd'; A = a + 2; B = 0; }
          return 0;
        }
        return stuck("oe0 next to gap 0 (c=0), 1, 2 or 4");
      }
      if (h.g == 2) {
        u64 c = h.c;
        if (L == 1) { cnt("abn", 20 + 6 * (u128)B + 4 * (u128)c); env.pop_back(); A -= 2; B = add(B, add(c, 3)); return 0; }
        Bk r0 = env[L - 2];
        if (r0.g >= 1) { cnt("ab", 20 + 6 * (u128)B + 4 * (u128)c); env.pop_back(); env.back().g -= 1; A -= 2; B = add(B, add(c, 3)); return 0; }
        if (r0.c >= 2) { cnt("ab_z", 28 + 6 * (u128)B + 4 * (u128)c); env.pop_back(); env.back() = { 1, r0.c - 2 }; A -= 2; B = add(B, add(c, 4)); return 0; }
        return stuck("absorb at gap 2 then (0,c<2)");
      }
      return stuck("drain at gap 0");
    }
    if (A == 2) {
      if (L == 0) { cnt("end2n", 11 + 2 * (u128)B); env.push_back({ 1, add(B, 1) }); A = 1; B = 0; return 0; }
      if (env.back().g >= 1) { cnt("end2", 11 + 2 * (u128)B); env.back().g -= 1; env.push_back({ 1, add(B, 1) }); canonTop(2); A = 1; B = 0; return 0; }
      return stuck("end2 at gap 0");
    }
    u64 n = A == 1 ? add(B, 3) : add(B, 2);
    u128 st = A == 1 ? 6 + 2 * (u128)B : 4 + 2 * (u128)B;
    if (L == 0) { cnt(A == 1 ? "end1n" : "end0n", st); mkT(n); return 0; }
    if (env.back().g >= 1) { cnt(A == 1 ? "end1" : "end0", st); env.back().g -= 1; mkT(n); return 0; }
    return stuck("end0/1 at gap 0");
  }
  if (kind == 't') {
    if (L && env.back().g == 2) { cnt("halt_t", 2 + 2 * (u128)A); return 1; }
    if (A >= 1) {
      if (L == 0) { cnt("tbn", 3 + 2 * (u128)A); kind = 'd'; A = add(mul(2, A), 2); B = 0; return 0; }
      Bk& h = env.back();
      if (h.g >= 5) { cnt("tb", 3 + 2 * (u128)A); h.g -= 4; kind = 'd'; A = add(mul(2, A), 2); B = 0; return 0; }
      if (h.g == 0 && h.c >= 1) { cnt("tseg", 4 + 2 * (u128)A); h.g = 1; h.c -= 1; kind = 'd'; A = mul(2, A) - 1; B = 0; return 0; }
    }
    return stuck("T next to gap 0 (c=0), 1, 3 or 4, or T(0)");
  }
  // p
  u128 st = 24 + 3 * (u128)A + 7 * (u128)B;
  if (L == 0 || env.back().g >= 5) {
    if (B & 1) { cnt("podd", st); if (L) env.back().g -= 3; env.push_back({ add(A, 1), add(B, 2) }); canonTop(2); if (!dry) { gapsMade++; if (A + 1 > maxGap) maxGap = A + 1; } kind = 'd'; A = 1; B = 0; return 0; }
    if (A >= 2) { cnt("peven", 44 + 11 * (u128)B); if (L) env.back().g -= 4; kind = 'd'; A -= 1; B = add(B, 4); return 0; }
    return stuck("peven with A < 2");
  }
  u64 g = env.back().g;
  if ((g == 3 || g == 4) && (B & 1)) { cnt(g == 3 ? "podd3" : "podd4", st); env.back().g -= 3; env.push_back({ add(A, 1), add(B, 2) }); canonTop(2); if (!dry) gapsMade++; kind = 'd'; A = 1; B = 0; return 0; }
  return stuck("parity tail at gap 0..4");
}

static int F();
static bool dryStuck() {  // would F be stuck at the current node? (F's cases look at the top 3 blocks only)
  char k0 = kind; u64 a0 = A, b0 = B; size_t L = env.size(), m = L < 4 ? L : 4;
  std::vector<Bk> keep(env.end() - m, env.end());
  dry = true; int r = F(); dry = false;
  env.resize(L - m); env.insert(env.end(), keep.begin(), keep.end()); kind = k0; A = a0; B = b0;
  return r == 2;
}
// ---- hybrid fallback (lean/Hybrid.lean): machine steps on the written-out tape, read back after every step
static const int TRW[6][2] = {{1,1},{0,-1},{1,0},{1,0},{1,0},{1,1}}; // write
static const int TRM[6][2] = {{1,1},{1,0},{1,1},{-1,-1},{1,-1},{-1,1}}; // move (+1 R)
static const int TRS[6][2] = {{1,4},{2,-1},{3,3},{4,5},{0,3},{2,1}};    // next state, -1 halt
static u64 rawSteps = 0, rawEntries = 0, rawDecodes = 0; static size_t rawD = 0; static long rawBnd = 0;
static std::vector<std::string> stuckLog; static std::map<std::string, u64> stuckHist;
static int decodeC(const std::vector<uint8_t>& t, long h, long lo, long hi) {
  // state C, t[h]==0, t[h-1]==0 checked by caller. left nearest first from h-2 down to lo (trimmed: lo is the leftmost 1)
  while (lo < h && t[lo] == 0) lo++;
  long i = h - 2; u64 Bn = 0;
  while (i - 1 >= lo && t[i] == 1 && t[i - 1] == 0) { Bn++; i -= 2; }
  long j = i; while (j >= lo && t[j] == 1) j--;
  bool ok = true; for (long q = j; q >= lo; q--) if (t[q]) { ok = false; break; }
  char k = 'd'; u64 An = (u64)(i - j);
  if (!ok) { // P form: 1 1 1 0 then leftD
    long p = h - 2; if (!(p - 3 >= lo && t[p] == 1 && t[p - 1] == 1 && t[p - 2] == 1 && t[p - 3] == 0)) return 0;
    i = p - 4; Bn = 0; while (i - 1 >= lo && t[i] == 1 && t[i - 1] == 0) { Bn++; i -= 2; }
    j = i; while (j >= lo && t[j] == 1) j--;
    for (long q = j; q >= lo; q--) if (t[q]) return 0;
    k = 'p'; An = (u64)(i - j);
  }
  // env from h+1 .. hi (trim trailing zeros)
  long e = hi; if (rawD > 0) e = rawBnd - 1; else while (e > h && t[e] == 0) e--;
  std::vector<Bk> lst; long q = h + 1;
  while (q <= e) {
    u64 g = 0; while (q <= e && t[q] == 0) { g++; q++; }
    u64 p = 0; while (q + 1 <= e && t[q] == 1 && t[q + 1] == 0) { p++; q += 2; }
    if (q <= e && t[q] == 1) { lst.push_back({g, p}); q++; }
    else if (p >= 1) { lst.push_back({g, p - 1}); q -= 1; }
    else return 0;
  }
  kind = k; A = An; B = Bn; env.resize(rawD);
  for (long z = (long)lst.size() - 1; z >= 0; z--) env.push_back(lst[z]);
  canonTop(lst.size());
  return 1;
}
static int decodeE(const std::vector<uint8_t>& t, long h, long lo, long hi) {
  for (long q = lo; q < h; q++) if (t[q]) return 0;
  long e = hi; if (rawD > 0) e = rawBnd - 1; else while (e >= h && t[e] == 0) e--;
  u64 n = 0; long q = h; while (q + 1 <= e && t[q] == 0 && t[q + 1] == 1) { n++; q += 2; }
  std::vector<Bk> lst;
  while (q <= e) {
    u64 g = 0; while (q <= e && t[q] == 0) { g++; q++; }
    u64 p = 0; while (q + 1 <= e && t[q] == 1 && t[q + 1] == 0) { p++; q += 2; }
    if (q <= e && t[q] == 1) { lst.push_back({g, p}); q++; }
    else if (p >= 1) { lst.push_back({g, p - 1}); q -= 1; }
    else return 0;
  }
  env.resize(rawD); for (long z = (long)lst.size() - 1; z >= 0; z--) env.push_back(lst[z]);
  canonTop(lst.size()); mkT(n); return 1;
}
static int rawRun() {  // from the current (stuck) node; 0 = back on a node, 1 = halt
  rawEntries++;
  // materialize the head region and the top blocks of the environment; deeper blocks stay in env[0..rawD)
  u128 cells = 2 * (u128)A + 2 * (u128)B + 8; size_t L = env.size(), m = 0;
  u128 base = cells; for (size_t z = 0; z < 3 && z < L; z++) base += (u128)env[L - 1 - z].g + 2 * (u128)env[L - 1 - z].c + 1;
  const u128 BUDGET = getenv("RAWBUDGET") ? (u128)strtoull(getenv("RAWBUDGET"), 0, 10) : std::max((u128)1 << 24, 2 * base);
  while (m < L) { const Bk& b = env[L - 1 - m]; u128 add_ = (u128)b.g + 2 * (u128)b.c + 1; if (m >= 1 && cells + add_ > BUDGET) break; cells += add_; m++; }
  if (cells > (u128)3000000000ULL) die("raw fallback tape too large");
  rawD = L - m;
  long M = 1024, N = (long)cells + 2 * M; std::vector<uint8_t> t(N, 0);
  long p = M; int st; long h0;
  if (kind == 't') { st = 4; h0 = p; for (u64 i = 0; i < A; i++) { t[p++] = 0; t[p++] = 1; } }
  else { st = 2; for (u64 i = 0; i < A; i++) t[p++] = 1; for (u64 i = 0; i < B; i++) { t[p++] = 0; t[p++] = 1; } if (kind == 'p') { t[p++] = 1; t[p++] = 1; t[p++] = 1; } t[p++] = 0; h0 = p; p++; }
  for (size_t z = L; z-- > rawD; ) { p += env[z].g; for (u64 i = 0; i < env[z].c; i++) { t[p++] = 1; t[p++] = 0; } t[p++] = 1; }
  rawBnd = (rawD > 0) ? p : N - 2;  // with deeper blocks, cells from rawBnd on are not on this tape
  long h = h0, lo = M, hi = p;
  u64 s = 0, lastTry = 0, gapTry = getenv("RAWGAP") ? strtoull(getenv("RAWGAP"), 0, 10) : (u64)(N / 16) + 64;
  for (;;) {
    if (s > 50000000000ULL) die("raw fallback longer than 5e10 steps");
    if (rawD > 0 && h >= rawBnd - 2) die("raw fallback reached the blocks that were not written out");
    if ((s & 0x3fffffff) == 0 && s) { fprintf(stderr, "raw %llu steps h-lo %ld hi-h %ld st %d decodes %llu last %c(%llu,%llu) env %zu why %s\n", s, h - lo, hi - h, st, rawDecodes, kind, A, B, env.size(), lastWhy); }
    if (h <= 1 || h >= N - 2) die("raw fallback ran off its tape");
    int r = t[h]; int ns = TRS[st][r];
    if (ns < 0) { steps += s; rawSteps += s; return 1; }
    t[h] = TRW[st][r]; h += TRM[st][r]; st = ns; s++;
    if (h < lo) lo = h; if (h > hi) hi = h;
    if (s - lastTry < gapTry && s > 1) continue;
    bool got;
    if (st == 2 && t[h] == 0 && t[h - 1] == 0) got = decodeC(t, h, lo, hi);
    else if (st == 4) got = decodeE(t, h, lo, hi);
    else continue;
    lastTry = s;  // after a read-back attempt, worked or not, the next one is gapTry steps later
    if (got) { rawDecodes++; if (!dryStuck()) break; }
  }
  steps += s; rawSteps += s; return 0;
}
static void save(const char* tag) {
  std::string p = dir + "/state.txt", t = p + ".tmp";
  FILE* f = fopen(t.c_str(), "w");
  fprintf(f, "%c %llu %llu %s %s %llu %llu %llu %llu %llu %llu\n", kind, A, B, s128(nodes).c_str(), s128(steps).c_str(), moves, maxA, maxB, maxEnv, gapsMade, maxGap);
  fprintf(f, "%zu\n", env.size()); for (auto& b : env) fprintf(f, "%llu %llu\n", b.g, b.c);
  fprintf(f, "%zu\n", rc.size()); for (auto& kv : rc) fprintf(f, "%s %s\n", kv.first.c_str(), s128(kv.second).c_str());
  fprintf(f, "%llu %llu %zu\n", rawSteps, rawEntries, stuckLog.size()); for (auto& x : stuckLog) fprintf(f, "%s\n", x.c_str());
  fprintf(f, "%zu\n", stuckHist.size()); for (auto& kv : stuckHist) fprintf(f, "%llu %s\n", kv.second, kv.first.c_str());
  fflush(f); fclose(f); rename(t.c_str(), p.c_str());
  std::string q = dir + "/PROGRESS", qt = q + ".tmp"; f = fopen(qt.c_str(), "w");
  long double ls = steps ? log10l((long double)steps) : 0;
  fprintf(f, "%s nodes %s (10^%.2Lf steps) moves %llu node %c(%llu,%llu) env %zu maxA %llu gaps %llu maxgap %llu stuck %llu\n", tag, s128(nodes).c_str(), ls, moves, kind, A, B, env.size(), maxA, gapsMade, maxGap, rawEntries);
  fclose(f); rename(qt.c_str(), q.c_str());
  printf("%s nodes %s steps %s (10^%.2Lf) moves %llu node %c(%llu,%llu) env %zu maxA %llu maxB %llu maxEnv %llu gaps %llu maxgap %llu\n", tag, s128(nodes).c_str(), s128(steps).c_str(), ls, moves, kind, A, B, env.size(), maxA, maxB, maxEnv, gapsMade, maxGap);
  fflush(stdout);
}
static bool load() {
  std::string p = dir + "/state.txt"; FILE* f = fopen(p.c_str(), "r"); if (!f) return false;
  char ns[64], ss[64]; size_t n;
  if (fscanf(f, " %c %llu %llu %63s %63s %llu %llu %llu %llu %llu %llu", &kind, &A, &B, ns, ss, &moves, &maxA, &maxB, &maxEnv, &gapsMade, &maxGap) != 11) die("bad ckpt");
  nodes = p128(ns); steps = p128(ss);
  if (fscanf(f, "%zu", &n) != 1) die("bad ckpt"); env.resize(n); for (auto& b : env) if (fscanf(f, "%llu %llu", &b.g, &b.c) != 2) die("bad ckpt");
  if (fscanf(f, "%zu", &n) != 1) die("bad ckpt"); for (size_t i = 0; i < n; i++) { char k[64], v[64]; if (fscanf(f, "%63s %63s", k, v) != 2) die("bad ckpt"); rc[k] = p128(v); }
  size_t m; if (fscanf(f, "%llu %llu %zu ", &rawSteps, &rawEntries, &m) == 3) for (size_t i = 0; i < m; i++) { char ln[512]; if (!fgets(ln, 512, f)) break; ln[strcspn(ln, "\n")] = 0; stuckLog.push_back(ln); }
  { size_t hn; if (fscanf(f, "%zu ", &hn) == 1) for (size_t i = 0; i < hn; i++) { unsigned long long v; char ln[512]; if (fscanf(f, "%llu ", &v) != 1 || !fgets(ln, 512, f)) break; ln[strcspn(ln, "\n")] = 0; stuckHist[ln] = v; } }
  fclose(f); return true;
}
int main(int argc, char** argv) {
  if (getenv("NOWALK")) useWalk = false;
  if (!strcmp(argv[1], "--trace")) {  // --trace K kind A B g c ... : K moves, print node and step count after each
    long K = atol(argv[2]); kind = argv[3][0]; A = strtoull(argv[4], 0, 10); B = strtoull(argv[5], 0, 10);
    for (int i = argc - 2; i >= 6; i -= 2) env.push_back({ strtoull(argv[i], 0, 10), strtoull(argv[i + 1], 0, 10) });
    target = (u128)1 << 100; steps = 0;
    for (long i = 0; i < K; i++) {
      int r = F();
      if (r == 2) { r = rawRun(); if (r) { printf("halt %s\n", s128(steps).c_str()); return 0; } }
      else if (r == 1) { printf("halt %s\n", s128(steps).c_str()); return 0; }
      printf("%s %c %llu %llu |", s128(steps).c_str(), kind, A, B); for (long z = (long)env.size() - 1; z >= 0; z--) printf(" %llu %llu", env[z].g, env[z].c); printf("\n");
    }
    return 0;
  }
  if (!strcmp(argv[1], "--raw")) {
    kind = argv[2][0]; A = strtoull(argv[3], 0, 10); B = strtoull(argv[4], 0, 10);
    for (int i = argc - 2; i >= 5; i -= 2) env.push_back({ strtoull(argv[i], 0, 10), strtoull(argv[i + 1], 0, 10) });
    int r = rawRun();
    if (r) printf("halt %llu\n", rawSteps);
    else { printf("%c %llu %llu %llu |", kind, A, B, rawSteps); for (long z = (long)env.size() - 1; z >= 0; z--) printf(" %llu %llu", env[z].g, env[z].c); printf("\n"); }
    return 0;
  }
  target = (u128)strtold(argv[1], 0); double secs = argc > 2 ? atof(argv[2]) : 1e18;
  const char* d = getenv("LR_CKPT"); dir = d ? d : ".";
  if (!load()) { kind = 'd'; A = 1; B = 0; nodes = 0; steps = 2; }  // S = D(1,0) at step 2
  time_t t0 = time(0), tl = t0;
  try {
  while (nodes < target) {
    int r = F(); moves++;
    if (A > maxA) maxA = A; if (B > maxB) maxB = B; if (env.size() > maxEnv) maxEnv = env.size();
    if (r == 1) { save("HALT"); return 0; }
    if (r == 2) {
      const char* why = lastWhy; char buf[256]; snprintf(buf, 256, "node %s: %c(%llu,%llu) env top %llu,%llu next %llu,%llu", s128(nodes).c_str(), kind, A, B,
        env.size() ? env.back().g : 0ULL, env.size() ? env.back().c : 0ULL, env.size() > 1 ? env[env.size()-2].g : 0ULL, env.size() > 1 ? env[env.size()-2].c : 0ULL);
      u64 s0 = rawSteps; int hr = rawRun();
      char b2[400]; snprintf(b2, 400, "%s [%s] -> %llu machine steps -> %s %c(%llu,%llu) env %zu", buf, why, rawSteps - s0, hr ? "HALT" : "node", kind, A, B, env.size());
      stuckHist[why]++; if (stuckLog.size() < 200) { stuckLog.push_back(b2); printf("%s\n", b2); fflush(stdout); }
      if (hr) { save("HALT"); return 0; }
      nodes++;  // count the re-entry as one move (the Lean hybrid counts one per machine step)
    }
    if ((moves & 0xfffff) == 0) { time_t now = time(0); if (now - tl >= 240) { save("ckpt"); tl = now; } if (now - t0 > secs) { save("pause"); return 10; } }
  }
  } catch (Overflow&) {
    std::string q = dir + "/PROGRESS", qt = q + ".tmp"; FILE* f = fopen(qt.c_str(), "w");
    fprintf(f, "OVERFLOW (64-bit counts) after node %s; last checkpoint kept\n", s128(nodes).c_str()); fclose(f); rename(qt.c_str(), q.c_str());
    printf("OVERFLOW at node %s\n", s128(nodes).c_str()); return 0;
  }
  save("done"); return 0;
}
