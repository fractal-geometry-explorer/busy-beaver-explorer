/* wordrun: exact simulation of a 2-symbol, 6-state Turing machine from blank tape on a tape of variable-length words.

   The tape is two stacks of tokens (word, count) on either side of the head; a word is 1 to 64 cells, and words of
   different lengths (say 7-cell and 6-cell words) live on one tape, which fixed-block macro machines cannot do.
   Every macro step is exact (the step count is exact, and the tape equals the plain run's at that step):
   - crossing rule: (state, entry side, word) -> (state, exit side, new word, steps), computed once by single steps
     on the word alone. If the head leaves on the far side in the state it entered with, all copies of the run are
     crossed at once (each copy sees the same word in the same state).
   - boundary cycle: the head is about to enter a run w^n; behind it lie z <= 24 cells Z and then copies of a word u
     with |u| = g|w| (g <= 16). Single steps on the window u^d Z w^g (d up to 4, or more for short words) until the
     head first leaves the window on the far side; if it never left on the near side, is back in its state and the
     window reads u^(d+1) Z, the same happens at every group of g copies, since the head only sees u-cells, Z and the
     copies it is in. So floor(n/g) groups are crossed in one macro step, leaving u^(k+floor(n/g)) Z behind.
     This is the moving defect of a bouncer that carries a phase shift or a converter across a run.
   - shift rule: the head moves back into the previous copy of the run while crossing; checked on two copies.
   - otherwise one copy is crossed (or bounced off) by its crossing rule.
   Cells written outside runs are single-cell tokens; once more than 2*maxw pile up above the last word token, the
   outermost ones are folded into the word of the token beneath, or the longest dictionary word that repeats over
   the cells seen, or the longest that matches, else frozen. Dictionary: the seed words and every word that a jump
   produces. Tokenization never changes the tape, only how it is cut.

   usage: wordrun MACHINE MAX_STEPS [WORDS] [REPORT_EVERY_MACRO] [MAX_SECONDS]
          WORDS: comma-separated seed words of cells, e.g. 1111110,1111101 ("-" for none)
          prints "running STEPS ..." (stopped at the first macro step at or past MAX_STEPS; STEPS exact) or "halted N".
   env    CHECK=file  write "steps state dirR headpos tape" every REPORT macro steps; tools/c/wordcheck.c compares
                      each line with a plain run, cell for cell.
          LR_CKPT=dir checkpoint/resume (longrun contract: state.bin by rename every 240 s, PROGRESS, RESULT).
          wordrun --verify (with LR_CKPT) checks a checkpoint. ONES=1 prints the number of 1s at the end. TRACE, DUMP, STATS, FINALDUMP,
                      BCMIN: debugging.
   Checked (wordcheck.c, tape and state equal to the plain run's at every snapshot): 1,091 snapshots to 3*10^9 steps
   of 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB, and runs of five other holdouts (see the 14 Dec 2026 note); for
   1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB also the same number of 1s (644,556) as the chunk simulator chunkrun.c
   at step 300,001,032,299. */
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <ctime>
#include <vector>
#include <unordered_map>
#include <string>
#include <cmath>
#include <algorithm>
#include <cstddef>
typedef unsigned __int128 u128;
static int WR[6][2], MV[6][2], NX[6][2];

struct Word { uint64_t bits; int len; };
static std::vector<Word> words;
static std::unordered_map<uint64_t, int> wid;   // key: bits*67+len hashed
static std::vector<char> isdict;
static uint64_t key(uint64_t b, int l) { return b * 0x9E3779B97F4A7C15ULL ^ (uint64_t)l * 0xC2B2AE3D27D4EB4FULL; }
static int intern(uint64_t b, int l) {
  if (l < 64) b &= ((1ULL << l) - 1);
  uint64_t k = key(b, l);
  auto it = wid.find(k);
  if (it != wid.end()) {
    // verify (hash collision guard)
    for (int i = it->second; ; ) { if (words[i].bits == b && words[i].len == l) return i; break; }
    fprintf(stderr, "hash collision\n"); exit(7);
  }
  int id = words.size(); words.push_back({b, l}); isdict.push_back(l == 1); wid[k] = id; return id;
}
struct Rule { int ok; int st; int exitR; int nw; uint64_t steps; int halt; int hpos; };
static std::vector<Rule> rules;   // index (id*6+s)*2+fromRight
static Rule &rule(int id, int s, int fromRight) {
  size_t i = ((size_t)id * 6 + s) * 2 + fromRight;
  if (rules.size() <= i) rules.resize((words.size() + 64) * 12);
  Rule &r = rules[i];
  if (!r.ok) {
    Word w = words[id]; uint64_t b = w.bits; int p = fromRight ? w.len - 1 : 0; int st = s; uint64_t k = 0;
    r.halt = 0;
    for (;;) {
      int c = (b >> p) & 1;
      if (NX[st][c] < 0) { r.halt = 1; r.hpos = p; break; }
      if (WR[st][c]) b |= 1ULL << p; else b &= ~(1ULL << p);
      p += MV[st][c]; st = NX[st][c]; k++;
      if (p < 0) { r.exitR = 0; break; }
      if (p >= w.len) { r.exitR = 1; break; }
      if (k > 100000000ULL) { fprintf(stderr, "word loop: never leaves a finite word\n"); exit(6); }
    }
    int nw = intern(b, w.len);
    Rule &rr = rules[((size_t)id * 6 + s) * 2 + fromRight];  // intern may not resize rules; recompute ref anyway
    rr.st = st; rr.nw = nw; rr.steps = k; rr.ok = 1; rr.halt = r.halt; rr.hpos = r.hpos; rr.exitR = r.exitR;
    return rr;
  }
  return r;
}

/* Shift rule for a run w^n (n >= 2) entered at its near edge in state s: simulate on two copies (plus the far
   boundary). T1 = first entry into copy 1 (state s1), T2 = first entry into copy 2 (state s2). If the head never
   leaves the window on the near side, s2 == s1 and copy 1 at T2 equals copy 0 at T1, then the motion is the same in
   every copy shifted by one word: entering copy n happens at T1 + (n-1)(T2-T1) in state s1, copies 0..n-2 then hold
   copy 0 at T2 (c0f) and copy n-1 holds copy 0 at T1 (chalf). */
struct Shift { int ok, good, s1, c0f, chalf; uint64_t T1, D; };
static std::vector<Shift> shifts;
static Shift &shift(int id, int s, int fromRight) {
  size_t i = ((size_t)id * 6 + s) * 2 + fromRight;
  if (shifts.size() <= i) shifts.resize((words.size() + 64) * 12);
  if (shifts[i].ok) return shifts[i];
  Word w = words[id]; int l = w.len; int N = 3 * l; unsigned char c[192];
  for (int k = 0; k < 3; k++) for (int j = 0; j < l; j++) c[k * l + j] = (w.bits >> j) & 1;
  int p = fromRight ? N - 1 : 0, st = s; uint64_t k = 0, T1 = 0; int s1 = -1, good = 0;
  unsigned char h0[64]; uint64_t c0f = 0, chb = 0;
  auto copyidx = [&](int pos) { int ci = pos / l; return fromRight ? 2 - ci : ci; };
  for (;;) {
    int v = c[p];
    if (NX[st][v] < 0) break;
    c[p] = WR[st][v]; p += MV[st][v]; st = NX[st][v]; k++;
    if (p < 0 || p >= N) break;          // left the window: on the near side (fail) or far side (impossible before T2)
    int ci = copyidx(p);
    if (ci == 1 && s1 < 0) { s1 = st; T1 = k; int base = fromRight ? 2 * l : 0; for (int j = 0; j < l; j++) h0[j] = c[base + j]; }
    if (ci == 2) {
      if (st != s1) break;
      int b0 = fromRight ? 2 * l : 0, b1 = l;
      int same = 1; for (int j = 0; j < l; j++) if (c[b1 + j] != h0[j]) { same = 0; break; }
      if (!same) break;
      for (int j = 0; j < l; j++) { if (c[b0 + j]) c0f |= 1ULL << j; if (h0[j]) chb |= 1ULL << j; }
      good = 1; break;
    }
    if (k > 10000000ULL) break;
  }
  Shift r; r.ok = 1; r.good = good;
  if (good) { r.s1 = s1; r.T1 = T1; r.D = k - T1; r.c0f = intern(c0f, l); r.chalf = intern(chb, l); }
  if (shifts.size() <= i) shifts.resize((words.size() + 64) * 12);
  shifts[i] = r; return shifts[i];
}
struct Tok { int id; uint64_t n; int fr; };
static int id0, id1;
static std::vector<Tok> S[2];
static int maxw = 1; static uint64_t cnt[4]; static std::unordered_map<uint64_t,uint64_t> hot;
static void push_raw(int side, int id, uint64_t n) {
  auto &st = S[side];
  if (!st.empty() && st.back().id == id && !st.back().fr) st.back().n += n; else st.push_back({id, n, 0});
}
static void adddict(int id) { if (!isdict[id]) { isdict[id] = 1; if (words[id].len > maxw) maxw = words[id].len; } }

// Streaming tokenizer: literal (single-cell) tokens pile up on top of a stack as the head writes them. Once more than
// maxw of them lie above the last word token (or frozen cell), the outermost cells are folded: into the word of the
// token beneath if they spell it, else into the longest dictionary word they spell, else the outermost cell is
// frozen (left as a literal for good). The maxw cells nearest the head stay literal.
static inline bool lit(const Tok &t) { return words[t.id].len == 1 && !t.fr; }
static void fold(int side) {
  auto &st = S[side];
  for (;;) {
    int i = (int)st.size() - 1; uint64_t tot = 0;
    while (i >= 0 && lit(st[i])) { tot += st[i].n; i--; }
    if (tot <= (uint64_t)(2 * maxw)) return;
    // outermost cells in push order
    int cells[128]; int nc = 0;
    for (int q = i + 1; q < (int)st.size() && nc < 2 * maxw; q++) for (uint64_t c = 0; c < st[q].n && nc < 2 * maxw; c++) cells[nc++] = (int)words[st[q].id].bits;
    auto along = [&](const Word &w, int j) { int bit = side == 0 ? j : w.len - 1 - j; return (int)((w.bits >> bit) & 1); };
    auto spells = [&](int id) { const Word &w = words[id]; if (w.len > nc) return false;
      for (int j = 0; j < w.len; j++) if (along(w, j) != cells[j]) return false; return true; };
    auto periodic = [&](int id) { const Word &w = words[id]; if (2 * w.len > nc) return false;
      for (int j = 0; j < nc; j++) if (along(w, j % w.len) != cells[j]) return false; return true; };
    int use = -1;
    if (i >= 0 && !st[i].fr && words[st[i].id].len > 1 && spells(st[i].id)) use = st[i].id;
    int best = -1, bestp = -1;
    if (use < 0) for (int l = maxw; l >= 2; l--) {
      uint64_t b = 0; for (int j = 0; j < l; j++) { int bit = side == 0 ? j : l - 1 - j; if (cells[j]) b |= 1ULL << bit; }
      auto it = wid.find(key(b, l));
      if (it == wid.end() || !isdict[it->second] || words[it->second].bits != b || words[it->second].len != l) continue;
      if (best < 0) best = it->second;
      if (bestp < 0 && periodic(it->second)) { bestp = it->second; break; }
    }
    if (use < 0) use = bestp >= 0 ? bestp : best;
    int l = use >= 0 ? words[use].len : 1;
    int rem = l; int q = i + 1;
    while (rem) { if (st[q].n <= (uint64_t)rem) { rem -= st[q].n; st.erase(st.begin() + q); } else { st[q].n -= rem; rem = 0; } }
    if (use >= 0) {
      if (i >= 0 && st[i].id == use && !st[i].fr) st[i].n++;
      else st.insert(st.begin() + i + 1, Tok{use, 1, 0});
    } else {
      int v = cells[0];
      if (i >= 0 && st[i].fr && st[i].id == (v ? id1 : id0)) st[i].n++;
      else st.insert(st.begin() + i + 1, Tok{v ? id1 : id0, 1, 1});
    }
  }
}
static void push(int side, int id, uint64_t n) {
  if (isdict[id]) {
    push_raw(side, id, n);
    if (words[id].len == 1) fold(side);
    return;
  }
  // not a dictionary word: push its cells (nearest-to-head last)
  Word w = words[id];
  for (uint64_t c = 0; c < n; c++)
    for (int j = 0; j < w.len; j++) {
      int bit = side == 0 ? j : w.len - 1 - j;     // left stack: push cells left to right
      push_raw(side, ((w.bits >> bit) & 1) ? id1 : id0, 1);
      fold(side);
    }
}
/* Boundary cycle: the head is about to enter a run w^n (n >= 2) from its near edge in state s. Behind it lie z cells Z
   (0 <= z <= 24, tried in increasing order) and then at least d copies of a word u with |u| = |w|. Simulate on the
   window u^d Z w until the head first leaves copy 0 of w on the far side (time T). If the head never leaves the
   window on the near side and at time T the state is s again and the window reads u^(d+1) Z, then the same happens
   at every copy (the head only ever sees u-cells, Z and the copy it is in): crossing all n copies takes n*T steps
   and leaves u^(k+n) Z behind the head. */
struct BC { int good; uint64_t T; };
static std::unordered_map<std::string, BC> bcache;
static u128 steps_add; static uint64_t BCMIN = 16;
static int bc_jump(int side, int s, int dirR, Tok t) {
  auto &bk = S[1 - side];
  int l1 = words[t.id].len;
  const int NB = 200; unsigned char bc[NB]; int nb = 0;
  for (int i = (int)bk.size() - 1; i >= 0 && nb < NB; i--) {
    Word x = words[bk[i].id];
    for (uint64_t c = 0; c < bk[i].n && nb < NB; c++)
      for (int j = 0; j < x.len && nb < NB; j++) { int bit = (side == 1) ? x.len - 1 - j : j; bc[nb++] = (x.bits >> bit) & 1; }
  }
  uint64_t hk = 1469598103934665603ULL ^ ((uint64_t)t.id * 1000003 + s * 7 + dirR + 13 * (uint64_t)nb);
  for (int j = 0; j < nb; j++) { hk ^= bc[j] + 1; hk *= 1099511628211ULL; }
  static std::unordered_map<uint64_t, int> acache;   // attempt cache: 0 = fails for every g, z
  { auto ai = acache.find(hk); if (ai != acache.end() && ai->second == 0) return 0; }
  Word w = words[t.id];
  auto wAlong = [&](int idx) { idx %= l1; return (int)((w.bits >> (dirR ? idx : w.len - 1 - idx)) & 1); };
  for (int g = 1; g <= 16 && g * l1 <= 64; g++) {
    if (t.n < (uint64_t)(2 * g) || t.n < BCMIN) break;
    int l = g * l1;
    int dmax = l >= 8 ? 4 : 32 / l;
    for (int z = 0; z <= 24; z++) {
      if (z + l > nb) break;
      int d = 0;
      while (d < dmax && z + (d + 1) * l <= nb) {
        int same = 1; for (int j = 0; j < l; j++) if (bc[z + d * l + j] != bc[z + j]) { same = 0; break; }
        if (!same) break; d++;
      }
      if (d < 1) continue;
      std::string a;
      for (int q = z + d * l - 1; q >= 0; q--) a += (char)bc[q];
      size_t w0 = a.size();
      for (int j = 0; j < l; j++) a += (char)wAlong(j);
      std::string key = a; key += (char)s; key += (char)z; key += (char)d; key += (char)l; key += (char)dirR;
      auto it = bcache.find(key);
      BC res;
      if (it != bcache.end()) res = it->second;
      else {
        std::string c = a; long p = w0; int st = s; uint64_t T = 0; res.good = 0; res.T = 0;
        for (;;) {
          int v = c[p];
          if (NX[st][v] < 0) break;
          c[p] = WR[st][v]; p += MV[st][v] * (dirR ? 1 : -1); st = NX[st][v]; T++;
          if (p < 0) break;
          if (p >= (long)c.size()) {
            if (st != s) break;
            int okk = 1;
            for (int j = 0; j < l && okk; j++) if (c[j] != a[j]) okk = 0;
            for (size_t j = l; j < c.size() && okk; j++) if (c[j] != a[j - l]) okk = 0;
            if (okk) { res.good = 1; res.T = T; }
            break;
          }
          if (T > 1000000) break;
        }
        if (bcache.size() > 2000000) bcache.clear();
        bcache[key] = res;
      }
      if (!res.good) continue;
      uint64_t N = t.n / g;
      int rem = z;
      while (rem) { Tok &tt = bk.back(); uint64_t cl = (uint64_t)words[tt.id].len;
        if (cl == 1) { if (tt.n <= (uint64_t)rem) { rem -= tt.n; bk.pop_back(); } else { tt.n -= rem; rem = 0; } }
        else {
          Word x = words[tt.id]; if (!--tt.n) bk.pop_back();
          int cellsx[64]; for (int j = 0; j < x.len; j++) { int bit = (side == 1) ? x.len - 1 - j : j; cellsx[j] = (x.bits >> bit) & 1; }
          int take = rem < x.len ? rem : x.len; rem -= take;
          for (int j = x.len - 1; j >= take; j--) push_raw(1 - side, cellsx[j] ? id1 : id0, 1);
        }
      }
      uint64_t ub = 0; for (int j = 0; j < l; j++) { int cell = bc[z + j]; int bit = (side == 1) ? l - 1 - j : j; if (cell) ub |= 1ULL << bit; }
      int uid = intern(ub, l); if (l > 1) adddict(uid);
      push_raw(1 - side, uid, N);
      for (int q = z - 1; q >= 0; q--) push_raw(1 - side, bc[q] ? id1 : id0, 1);
      fold(1 - side);
      S[side].back().n -= N * g; if (!S[side].back().n) S[side].pop_back();
      steps_add = (u128)res.T * N; return 1;
    }
  }
  if (acache.size() > 4000000) acache.clear();
  if (t.n >= 64) acache[hk] = 0;   // all g <= 16 were tried
  return 0;
}
static std::string tapestr(long *headpos) {
  std::string l, r;
  for (auto &t : S[0]) { Word w = words[t.id]; for (uint64_t c = 0; c < t.n; c++) for (int j = 0; j < w.len; j++) l += (char)('0' + ((w.bits >> j) & 1)); }
  for (int i = (int)S[1].size() - 1; i >= 0; i--) { Word w = words[S[1][i].id]; for (uint64_t c = 0; c < S[1][i].n; c++) for (int j = 0; j < w.len; j++) r += (char)('0' + ((w.bits >> j) & 1)); }
  *headpos = l.size();
  return l + r;
}
static void pr128(FILE *f, u128 x) { char b[50]; int i = 49; b[i] = 0; do { b[--i] = '0' + (int)(x % 10); x /= 10; } while (x); fputs(b + i, f); }


// ---- checkpoints (longrun contract): LR_CKPT=dir -> state.bin (atomic rename), PROGRESS, RESULT
static const char *CK = 0;
static uint64_t fnv(const void *p, size_t n, uint64_t h) { const unsigned char *c = (const unsigned char*)p; for (size_t i = 0; i < n; i++) { h ^= c[i]; h *= 1099511628211ULL; } return h; }
struct Hdr { char magic[8]; char m[48]; u128 steps; uint64_t macro; int s, dirR, maxw; uint64_t nwords, n0, n1, hash; };
static void ck_write(const char *name, const std::string &data) {
  std::string fn = std::string(CK) + "/" + name, tmp = fn + ".tmp";
  FILE *f = fopen(tmp.c_str(), "wb"); if (!f) { perror("ckpt"); exit(2); }
  fwrite(data.data(), 1, data.size(), f); fflush(f); fclose(f); rename(tmp.c_str(), fn.c_str());
}
static std::string ser(const char *m, u128 steps, uint64_t macro, int s, int dirR) {
  Hdr h; memset(&h, 0, sizeof h); memcpy(h.magic, "WORDRUN1", 8); strncpy(h.m, m, 47);
  h.steps = steps; h.macro = macro; h.s = s; h.dirR = dirR; h.maxw = maxw; h.nwords = words.size(); h.n0 = S[0].size(); h.n1 = S[1].size();
  std::string body;
  for (size_t i = 0; i < words.size(); i++) { body.append((char*)&words[i].bits, 8); body.append((char*)&words[i].len, 4); char d = isdict[i]; body.append(&d, 1); }
  for (int sd = 0; sd < 2; sd++) for (auto &t : S[sd]) { body.append((char*)&t.id, 4); body.append((char*)&t.n, 8); body.append((char*)&t.fr, 4); }
  h.hash = fnv(body.data(), body.size(), fnv(&h, offsetof(Hdr, hash), 1469598103934665603ULL));
  return std::string((char*)&h, sizeof h) + body;
}
static int deser(const char *m, u128 *steps, uint64_t *macro, int *s, int *dirR) {
  std::string fn = std::string(CK) + "/state.bin"; FILE *f = fopen(fn.c_str(), "rb"); if (!f) return 0;
  std::string d; char buf[1 << 16]; size_t r; while ((r = fread(buf, 1, sizeof buf, f)) > 0) d.append(buf, r); fclose(f);
  if (d.size() < sizeof(Hdr)) { fprintf(stderr, "bad ckpt\n"); exit(2); }
  Hdr h; memcpy(&h, d.data(), sizeof h);
  if (memcmp(h.magic, "WORDRUN1", 8)) { fprintf(stderr, "bad ckpt magic\n"); exit(2); }
  if (m && strncmp(h.m, m, 47)) { fprintf(stderr, "ckpt of another machine\n"); exit(2); }
  const char *b = d.data() + sizeof h; size_t bl = d.size() - sizeof h;
  if (bl != h.nwords * 13 + (h.n0 + h.n1) * 16 || fnv(b, bl, fnv(&h, offsetof(Hdr, hash), 1469598103934665603ULL)) != h.hash) { fprintf(stderr, "checkpoint fails its check\n"); exit(2); }
  words.clear(); wid.clear(); isdict.clear(); rules.clear(); shifts.clear();
  for (uint64_t i = 0; i < h.nwords; i++) { uint64_t bits; int len; memcpy(&bits, b, 8); memcpy(&len, b + 8, 4); char dd = b[12]; b += 13;
    int id = intern(bits, len); if ((uint64_t)id != i) { fprintf(stderr, "ckpt word table\n"); exit(2); } isdict[id] = dd; }
  S[0].clear(); S[1].clear();
  for (int sd = 0; sd < 2; sd++) for (uint64_t i = 0; i < (sd ? h.n1 : h.n0); i++) { Tok t; memcpy(&t.id, b, 4); memcpy(&t.n, b + 4, 8); memcpy(&t.fr, b + 12, 4); b += 16;
    if (t.id < 0 || (uint64_t)t.id >= h.nwords || t.n == 0) { fprintf(stderr, "ckpt token\n"); exit(2); } S[sd].push_back(t); }
  *steps = h.steps; *macro = h.macro; *s = h.s; *dirR = h.dirR; maxw = h.maxw;
  return 1;
}
static uint64_t trace_from, trace_n;
int main(int argc, char **argv) {
  if (getenv("BCMIN")) BCMIN = strtoull(getenv("BCMIN"), 0, 10);
  if (getenv("TRACE")) { trace_from = strtoull(getenv("TRACE"), 0, 10); trace_n = getenv("TRACEN") ? strtoull(getenv("TRACEN"),0,10) : 2000; }
  CK = getenv("LR_CKPT");
  if (argc > 1 && !strcmp(argv[1], "--verify")) {
    if (!CK) return 2; u128 st; uint64_t mc; int ss, dr;
    if (!deser(0, &st, &mc, &ss, &dr)) { printf("no checkpoint\n"); return 0; }
    printf("ok macro %llu tokens %zu\n", (unsigned long long)mc, S[0].size() + S[1].size()); return 0;
  }
  if (argc < 3) { fprintf(stderr, "usage: wordrun MACHINE MAX_STEPS [WORDS] [REPORT] [MAXSEC]\n"); return 2; }
  const char *m = argv[1];
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *p = m + s * 7 + b * 3;
    if (p[2] == '-' ) { NX[s][b] = -1; WR[s][b] = 1; MV[s][b] = 1; }
    else { WR[s][b] = p[0] - '0'; MV[s][b] = p[1] == 'R' ? 1 : -1; NX[s][b] = p[2] - 'A'; }
  }
  long double maxsteps = strtold(argv[2], 0);
  id0 = intern(0, 1); id1 = intern(1, 1);
  if (argc > 3 && strcmp(argv[3], "-")) {
    char buf[4096]; strncpy(buf, argv[3], 4095);
    for (char *t = strtok(buf, ","); t; t = strtok(0, ",")) {
      int l = strlen(t); uint64_t b = 0; for (int j = 0; j < l; j++) if (t[j] == '1') b |= 1ULL << j;
      adddict(intern(b, l));
    }
  }
  uint64_t rep = argc > 4 ? strtoull(argv[4], 0, 10) : 0;
  double maxsec = argc > 5 ? atof(argv[5]) : 1e18;
  FILE *chk = getenv("CHECK") ? fopen(getenv("CHECK"), "w") : 0;
  time_t t0 = time(0);
  int s = 0, dirR = 1;   // dirR: head about to read the top of the right stack (moving right) or of the left stack
  // head starts on cell 0 reading it: model as "about to enter the right stack's top cell from the left"
  u128 steps = 0; uint64_t macro = 0; long lext = 0, rext = 0;  // blank cells taken from either end
  if (CK && deser(m, &steps, &macro, &s, &dirR)) { printf("resumed at macro %llu steps ", (unsigned long long)macro); pr128(stdout, steps); printf("\n"); fflush(stdout); }
  time_t lastck = time(0);
  for (;;) {
    if ((long double)steps >= maxsteps) break;
    int side = dirR ? 1 : 0;
    auto &st = S[side];
    if (st.empty()) { st.push_back({id0, 1, 0}); if (side) rext++; else lext++; }
    Tok t = st.back();
    Rule r = rule(t.id, s, dirR ? 0 : 1);
    macro++;
    if (trace_from && macro >= trace_from && macro < trace_from + trace_n) {
      Word ww = words[t.id]; printf("T %llu %c %c ", (unsigned long long)macro, 'A'+s, dirR?'R':'L');
      for (int j = 0; j < ww.len; j++) putchar('0' + ((ww.bits >> j) & 1)); printf("^%llu | Ltop:", (unsigned long long)t.n);
      for (int q = (int)S[0].size()-1, c2=0; q >= 0 && c2 < 4; q--, c2++) { Word x = words[S[0][q].id]; printf(" "); for (int j = 0; j < x.len; j++) putchar('0' + ((x.bits >> j) & 1)); printf("^%llu", (unsigned long long)S[0][q].n); }
      printf(" | Rtop:");
      for (int q = (int)S[1].size()-1, c2=0; q >= 0 && c2 < 4; q--, c2++) { Word x = words[S[1][q].id]; printf(" "); for (int j = 0; j < x.len; j++) putchar('0' + ((x.bits >> j) & 1)); printf("^%llu", (unsigned long long)S[1][q].n); }
      printf("\n"); fflush(stdout); }
    if (r.halt) {
      steps += r.steps; printf("halted "); pr128(stdout, steps + 1); printf("\n");
      if (CK) { ck_write("state.bin", ser(m, steps, macro, s, dirR)); std::string rs = "HALTED after steps+1; see stdout\n"; ck_write("RESULT", rs); }
      return 0;
    }
    int far = dirR ? r.exitR : !r.exitR;
    if (t.n >= BCMIN && !(far && r.st == s)) {
      if (bc_jump(side, s, dirR, t)) { cnt[2]++; steps += steps_add; goto after; }
    }
    if (t.n >= BCMIN && !(far && r.st == s)) {
      Shift sh = shift(t.id, s, dirR ? 0 : 1);
      if (sh.good) {
        st.pop_back(); cnt[1]++;
        steps += (u128)sh.T1 + (u128)sh.D * (t.n - 1);
        adddict(sh.c0f); adddict(sh.chalf);
        push(1 - side, sh.c0f, t.n - 1); push(1 - side, sh.chalf, 1);
        s = sh.s1;
        goto after;
      }
    }
    if (far && r.st == s && t.n > 1) {
      st.pop_back(); cnt[0]++;
      steps += (u128)r.steps * t.n;
      if (words[r.nw].len > 1) adddict(r.nw);
      push(1 - side, r.nw, t.n);
    } else if (far && t.n > 1) {
      // try a state cycle of p copies
      int cs = r.st; int p = 1; int seq[8]; seq[0] = r.nw; uint64_t k = r.steps; int okc = 0;
      while (p < 8 && (p + 1) * words[t.id].len <= 64) {
        Rule r2 = rule(t.id, cs, dirR ? 0 : 1);
        int far2 = dirR ? r2.exitR : !r2.exitR;
        if (r2.halt || !far2) break;
        seq[p++] = r2.nw; k += r2.steps; cs = r2.st;
        if (cs == s) { okc = 1; break; }
      }
      if (okc && t.n >= (uint64_t)p * 2) {
        uint64_t reps = t.n / p; int l = words[t.id].len; uint64_t b = 0;
        for (int i = 0; i < p; i++) { int ii = dirR ? i : p - 1 - i; b |= words[seq[ii]].bits << (i * l); }
        int cw = intern(b, p * l); adddict(cw); cnt[1]++;
        st.back().n -= reps * p; if (!st.back().n) st.pop_back();
        steps += (u128)k * reps;
        push(1 - side, cw, reps);
      } else {
        if (!--st.back().n) st.pop_back(); cnt[3]++; hot[(uint64_t)t.id*64+s*2+dirR]++;
        steps += r.steps; s = r.st;
        push(1 - side, r.nw, 1);
      }
    } else {
      if (!--st.back().n) st.pop_back(); cnt[3]++; hot[(uint64_t)t.id*64+s*2+dirR]++;
      steps += r.steps; s = r.st;
      if (far) push(1 - side, r.nw, 1);
      else { push(side, r.nw, 1); dirR = !dirR; }
    }
    after:
    if (CK && (macro & 0xfffff) == 0 && difftime(time(0), lastck) > (getenv("CKSEC") ? atof(getenv("CKSEC")) : 240)) {
      ck_write("state.bin", ser(m, steps, macro, s, dirR));
      char pb[256]; std::string ps; { char b2[50]; int i2 = 49; b2[i2] = 0; u128 x = steps; do { b2[--i2] = '0' + (int)(x % 10); x /= 10; } while (x); ps = b2 + i2; }
      snprintf(pb, sizeof pb, "steps=%s log10=%.3Lf macro=%llu tokens=%zu\n", ps.c_str(), log10l((long double)steps), (unsigned long long)macro, S[0].size() + S[1].size());
      ck_write("PROGRESS", pb); lastck = time(0);
    }
    if (rep && macro % rep == 0) {
      if (chk) { long hp; std::string ts = tapestr(&hp); pr128(chk, steps); fprintf(chk, " %c %d %ld %s\n", 'A' + s, dirR, hp, ts.c_str()); fflush(chk); }
      else {
        if (getenv("DUMP")) { for (int sd = 0; sd < 2; sd++) { printf(sd ? " || R:" : "L:"); auto &q = S[sd];
            int from = sd ? (int)q.size()-1 : 0, to = sd ? -1 : (int)q.size(), inc = sd ? -1 : 1;
            for (int i = from; i != to; i += inc) { Word w = words[q[i].id]; printf(" "); for (int j = 0; j < w.len; j++) putchar('0' + ((w.bits >> j) & 1)); if (q[i].n > 1) printf("^%llu", (unsigned long long)q[i].n); }
          } printf("  [state %c dirR %d]\n", 'A' + s, dirR); }
        size_t nt = S[0].size() + S[1].size();
        printf("macro %llu steps ", (unsigned long long)macro); pr128(stdout, steps);
        printf(" log10 %.3Lf tokens %zu words %zu elapsed %ld\n", log10l((long double)steps), nt, words.size(), (long)(time(0) - t0));
        fflush(stdout);
      }
      if (difftime(time(0), t0) > maxsec) break;
    }
  }
  if (getenv("STATS")) { printf("jumpall %llu shift %llu bcycle %llu single/other %llu\n",(unsigned long long)cnt[0],(unsigned long long)cnt[1],(unsigned long long)cnt[2],(unsigned long long)cnt[3]);
    std::vector<std::pair<uint64_t,uint64_t>> v(hot.begin(),hot.end()); std::sort(v.begin(),v.end(),[](auto&a,auto&b){return a.second>b.second;});
    for (size_t i=0;i<v.size()&&i<15;i++){ Word w=words[v[i].first/64]; int ss=(v[i].first%64)/2, dr=v[i].first%2; for(int j=0;j<w.len;j++)putchar('0'+((w.bits>>j)&1)); printf(" state %c dirR %d : %llu\n",'A'+ss,dr,(unsigned long long)v[i].second);} }
  if (getenv("FINALDUMP")) { for (int sd = 0; sd < 2; sd++) { printf(sd ? " || R:" : "L:"); auto &q = S[sd];
      int from = sd ? (int)q.size()-1 : 0, to = sd ? -1 : (int)q.size(), inc = sd ? -1 : 1; int shown = 0;
      for (int i = from; i != to && shown < 400; i += inc, shown++) { Word w = words[q[i].id]; printf(" "); for (int j = 0; j < w.len; j++) putchar('0' + ((w.bits >> j) & 1)); if (q[i].n > 1) printf("^%llu", (unsigned long long)q[i].n); if (q[i].fr) printf("*"); }
    } printf("  [state %c dirR %d]\n", 'A' + s, dirR); }
  if (CK) { ck_write("state.bin", ser(m, steps, macro, s, dirR));
    char b2[50]; int i2 = 49; b2[i2] = 0; u128 x = steps; do { b2[--i2] = '0' + (int)(x % 10); x /= 10; } while (x);
    std::string rs = std::string("running ") + (b2 + i2) + " macro " + std::to_string(macro) + " tokens " + std::to_string(S[0].size() + S[1].size()) + "\n";
    ck_write("RESULT", rs); ck_write("PROGRESS", rs); }
  if (getenv("ONES")) { u128 ones = 0; for (int sd = 0; sd < 2; sd++) for (auto &t : S[sd]) ones += (u128)__builtin_popcountll(words[t.id].bits) * t.n; printf("ones "); pr128(stdout, ones); printf("\n"); }
  printf("running "); pr128(stdout, steps);
  size_t nt = S[0].size() + S[1].size();
  printf(" macro %llu tokens %zu words %zu log10 %.3Lf\n", (unsigned long long)macro, nt, words.size(), log10l((long double)steps));
  return 0;
}
