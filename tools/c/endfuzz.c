// endfuzz: screen the END ZONES of a 6-state 2-symbol machine with random structured end words.
//
// Companion to fuzzscreen.c, which keeps the tape ends fixed and randomizes the bulk. Here the bulk is kept and
// the outer L cells of one end are replaced.
//
// usage: endfuzz MACHINE [TRIALS] [SEED] [W] [TC]
//
// 1. Run MACHINE from blank for TC steps (default 1e9; stops early if the tape leaves the buffer). Along the way,
//    for each side (left, right) and each zone length L in {10, 20, 40, 60}, sample the end word: the L + K cells
//    (K = 6, the overlap) inward from the outermost 1 of that side, whenever the head is more than L + K + 10
//    cells away from that outermost 1. Samples every ~1000 steps; distinct words are counted.
// 2. Templates. Default (TMPL=near): one per side. A "deep visit" is a step at which the head is within 3 cells of
//    that side's visited extreme. Take the first deep visit after the visited width reaches W cells (default 650),
//    or, if there is none, the last deep visit of the collection run; the template is the tape at the last time
//    before it that the head, moving outward, was D = 100 cells from the extreme (found in a second run from blank).
//    So the real run from each template reaches the fuzzed end within the trial, even on machines that visit an end
//    rarely. TMPL=mid: one template for both sides, at the first time the width reaches W, as in fuzzscreen.
// 3. Families, per side and per L (each TRIALS trials, run N = 30 W^2 steps capped to [2e6, 3e7], count halts):
//      obs    an observed end word, drawn by its sample count; spliced so that its K overlap cells match the
//             template next to the zone (the end may move by up to 8 cells; a word with no matching placement
//             is redrawn, and the redraws are counted). The placement with the smallest shift is used; halts
//             are also counted by shift (`halt_by_shift`, shifts -8..8), since a shift changes the tape length.
//      obsu   the same, but drawn uniformly over the distinct words (rare words weigh as much as common ones)
//      mut1   an observed word (as obs) with one random cell of the zone flipped; halts are histogrammed by the
//             flipped cell's distance from the end
//      mut3   three cells flipped
//      mk     a new word from the order-K Markov chain of the observed words (context = the K cells inward),
//             generated outward from the template's own overlap cells; a context never observed rejects the
//             word, so every (K+1)-cell window of the zone occurs in some observed end word
//      unif   uniform random zone (the outermost cell forced to 1)
//      mkp    as mk, but the chain also depends on the cell's distance from the end (each window occurs at that
//             distance in some observed word): a tighter, position-aware end language
//    and the control `real` (the template, one run).
//    For each trial the head's reach is tracked: a trial counts as `reached` if the head entered the zone.
//    Halts are located: in the zone (within L + 10 cells of the fuzzed end), at the other end, or in the bulk.
//    For obs / obsu / mk / mkp, the first 20 halting words are printed (outermost cell first).
// Env SIDES=1 (left only) / 2 (right only); LENS=10,20 (zone lengths); FAMS=obs,mut1,... (subset); N=steps.
// Output: one JSON line.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int NS[6][2], WR[6][2], MV[6][2];
static void parse(const char *s) {
  for (int q = 0; q < 6; q++)
    for (int y = 0; y < 2; y++) {
      const char *c = s + q * 7 + y * 3;
      if (c[2] == '-') { NS[q][y] = -1; WR[q][y] = 1; MV[q][y] = 1; continue; }
      WR[q][y] = c[0] - '0'; MV[q][y] = c[1] == 'R' ? 1 : -1; NS[q][y] = c[2] - 'A';
    }
}

static uint64_t rs;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

#define SZ (1 << 22)
static unsigned char tape[SZ], tmpls[2][SZ];
#define K 6
#define NL 4
static const int LENS[NL] = {10, 20, 40, 60};
#define WMAX (60 + K)

// ---- word tables: open addressing on (side, L) ----
typedef struct { uint64_t lo, hi; long long cnt; } ent_t;  // word bits: bit i = cell i inward (i < 128)
typedef struct { ent_t *e; long long cap, n, tot; double mk[1 << K][2]; double mkp[60][1 << K][2]; } tab_t;
static tab_t T[2][NL];
static uint64_t hsh(uint64_t a, uint64_t b) { uint64_t x = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x632BE59BD9B4E019ULL); x ^= x >> 31; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 29; return x; }
static void tins(tab_t *t, uint64_t lo, uint64_t hi) {
  if (t->n * 2 >= t->cap) {
    long long oc = t->cap; ent_t *oe = t->e;
    t->cap = oc ? oc * 2 : 1024; t->e = calloc(t->cap, sizeof(ent_t)); t->n = 0;
    for (long long i = 0; i < oc; i++) if (oe[i].cnt) {
      long long j = hsh(oe[i].lo, oe[i].hi) & (t->cap - 1);
      while (t->e[j].cnt) j = (j + 1) & (t->cap - 1);
      t->e[j] = oe[i]; t->n++;
    }
    free(oe);
  }
  long long j = hsh(lo, hi) & (t->cap - 1);
  while (t->e[j].cnt && (t->e[j].lo != lo || t->e[j].hi != hi)) j = (j + 1) & (t->cap - 1);
  if (!t->e[j].cnt) { t->e[j].lo = lo; t->e[j].hi = hi; t->n++; }
  t->e[j].cnt++; t->tot++;
}
static inline int wbit(uint64_t lo, uint64_t hi, int i) { return i < 64 ? (lo >> i) & 1 : (hi >> (i - 64)) & 1; }

// compact list for sampling
typedef struct { uint64_t lo, hi; long long cnt; } w_t;
static w_t *W_[2][NL]; static long long WN[2][NL];
static void compact(int s, int l) {
  tab_t *t = &T[s][l]; W_[s][l] = malloc((t->n + 1) * sizeof(w_t)); WN[s][l] = 0;
  for (long long i = 0; i < t->cap; i++) if (t->e[i].cnt) { W_[s][l][WN[s][l]].lo = t->e[i].lo; W_[s][l][WN[s][l]].hi = t->e[i].hi; W_[s][l][WN[s][l]].cnt = t->e[i].cnt; WN[s][l]++; }
  // Markov counts (context = K cells inward of cell i, i.e. cells i+1..i+K), over cells i < L
  memset(t->mk, 0, sizeof t->mk); memset(t->mkp, 0, sizeof t->mkp);
  for (long long k = 0; k < WN[s][l]; k++) for (int i = 0; i < LENS[l]; i++) {
    int c = 0; for (int j = 1; j <= K; j++) c = c * 2 + wbit(W_[s][l][k].lo, W_[s][l][k].hi, i + j);
    t->mk[c][wbit(W_[s][l][k].lo, W_[s][l][k].hi, i)] += W_[s][l][k].cnt;
    t->mkp[i][c][wbit(W_[s][l][k].lo, W_[s][l][k].hi, i)] += W_[s][l][k].cnt;
  }
}
static long long draw(int s, int l, int uniform) {
  long long n = WN[s][l]; if (!n) return -1;
  if (uniform) return rnd() % n;
  long long r = rnd() % T[s][l].tot, c = 0;
  for (long long k = 0; k < n; k++) { c += W_[s][l][k].cnt; if (r < c) return k; }
  return n - 1;
}

// cell at index i inward from outermost 1 at position e on side s (0 left, 1 right)
static inline long long pos(int s, long long e, int i) { return s ? e - i : e + i; }

static long long outer1(unsigned char *t, int s, long long lo, long long hi) {
  if (s) { for (long long x = hi; x >= lo; x--) if (t[x]) return x; return -1; }
  for (long long x = lo; x <= hi; x++) if (t[x]) return x; return -1;
}

// run from (t, h, q) for at most n steps; returns steps until halt, -1, or -2 (off buffer); tracks head range
static long long run(unsigned char *t, long long h, int q, long long n, long long *hpos, long long *mn, long long *mx) {
  long long a = h, b = h;
  for (long long i = 0; i < n; i++) {
    int y = t[h];
    int ns = NS[q][y];
    if (ns < 0) { *hpos = h; *mn = a; *mx = b; return i; }
    t[h] = WR[q][y]; h += MV[q][y]; q = ns;
    if (h < a) { a = h; if (h < 2) { *mn = a; *mx = b; return -2; } }
    if (h > b) { b = h; if (h > SZ - 3) { *mn = a; *mx = b; return -2; } }
  }
  *mn = a; *mx = b; return -1;
}

static const char *FN[] = {"obs", "obsu", "mut1", "mut3", "mk", "unif", "mkp"};
#define NF 7

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: endfuzz MACHINE [TRIALS] [SEED] [W] [TC]\n"); return 1; }
  const char *M = argv[1]; parse(M);
  int trials = argc > 2 ? atoi(argv[2]) : 100;
  rs = argc > 3 ? strtoull(argv[3], 0, 10) * 2654435761ULL + 88172645463325252ULL : 88172645463325252ULL;
  long long Wt = argc > 4 ? atoll(argv[4]) : 650;
  long long TC = argc > 5 ? (long long)atof(argv[5]) : 1000000000LL;
  static unsigned char cur[SZ];
  long long base = SZ / 2, h = base, lo = base, hi = base; int q = 0;
  long long steps = 0, nsamp = 0, next = 1000;
  int near = !(getenv("TMPL") && !strcmp(getenv("TMPL"), "mid"));
  const long long D = 100;
  long long tsnap[2] = {-1, -1}, th[2] = {0, 0}, tlo[2] = {0, 0}, thi[2] = {0, 0}; int tq[2] = {0, 0}, after[2] = {0, 0};
  long long lastcross[2] = {-1, -1}, tsel[2] = {-1, -1};
  memset(cur, 0, SZ);
#define SNAP(s) do { long long a_ = lo - 300, b_ = hi + 300; memset(tmpls[s] + (tlo[s] - 300 > 0 ? tlo[s] - 300 : 0), 0, tsnap[s] >= 0 ? (size_t)(thi[s] - tlo[s] + 601) : 0); \
    memcpy(tmpls[s] + a_, cur + a_, b_ - a_); tsnap[s] = steps; th[s] = h; tq[s] = q; tlo[s] = lo; thi[s] = hi; } while (0)
  for (; steps < TC; steps++) {
    int y = cur[h]; int ns = NS[q][y];
    if (ns < 0) { printf("{\"machine\":\"%s\",\"error\":\"halted from blank at %lld\"}\n", M, steps); return 0; }
    int mv = MV[q][y];
    cur[h] = WR[q][y]; h += mv; q = ns;
    if (h < lo) lo = h;
    if (h > hi) hi = h;
    if (h < 1024 || h > SZ - 1024) break;
    long long wd = hi - lo + 1;
    if (near) {
      int s = mv > 0;
      if ((mv < 0 && h - lo == D) || (mv > 0 && hi - h == D)) lastcross[s] = steps;
      if ((h - lo <= 3 || hi - h <= 3) && wd >= 2 * (10 + K) + 20) {
        int u = h - lo <= 3 ? 0 : 1;
        if (lastcross[u] >= 0 && !after[u]) { tsel[u] = lastcross[u]; if (wd >= Wt) after[u] = 1; }
      }
    } else if (tsnap[0] < 0 && wd >= Wt && (steps & 1023) == 0) { SNAP(0); SNAP(1); }
    if (steps == next) {
      next += 900 + (rnd() % 200);
      nsamp++;
      for (int s = 0; s < 2; s++) {
        long long e = outer1(cur, s, lo, hi); if (e < 0) continue;
        long long dist = s ? e - h : h - e;
        for (int l = 0; l < NL; l++) {
          int wl = LENS[l] + K; if (dist <= wl + 10 || wd < 2 * wl + 20) continue;
          uint64_t a = 0, b = 0;
          for (int i = 0; i < wl; i++) if (cur[pos(s, e, i)]) { if (i < 64) a |= 1ULL << i; else b |= 1ULL << (i - 64); }
          tins(&T[s][l], a, b);
        }
      }
    }
  }
  long long csteps = steps;
  if (near && (tsel[0] >= 0 || tsel[1] >= 0)) {  // second run from blank, to the selected steps
    long long TCm = tsel[0] > tsel[1] ? tsel[0] : tsel[1];
    memset(cur, 0, SZ); h = base; lo = base; hi = base; q = 0;
    for (steps = 0; steps <= TCm; steps++) {
      int y = cur[h]; int ns = NS[q][y];
      cur[h] = WR[q][y]; h += MV[q][y]; q = ns;
      if (h < lo) lo = h;
      if (h > hi) hi = h;
      for (int s = 0; s < 2; s++) if (steps == tsel[s]) SNAP(s);
    }
  }
  for (int s = 0; s < 2; s++) if (tsnap[s] < 0) SNAP(s);
  for (int s = 0; s < 2; s++) for (int l = 0; l < NL; l++) compact(s, l);
  long long N = 0;
  long long E[2][2];  // E[template][side]
  for (int t = 0; t < 2; t++) for (int u = 0; u < 2; u++) E[t][u] = outer1(tmpls[t], u, tlo[t], thi[t]);
  printf("{\"machine\":\"%s\",\"collect_steps\":%lld,\"samples\":%lld,\"tmpl\":\"%s\",\"trials\":%d", M, csteps, nsamp, near ? "near" : "mid", trials);
  long long NT[2];
  printf(",\"templates\":[");
  for (int t = 0; t < 2; t++) {
    long long width = thi[t] - tlo[t] + 1;
    N = 30 * width * width; if (N < 2000000) N = 2000000; if (N > 30000000) N = 30000000;
    if (getenv("N")) N = (long long)atof(getenv("N"));
    NT[t] = N;
    memcpy(tape, tmpls[t], SZ); long long hp, mn, mx; long long r = run(tape, th[t], tq[t], N, &hp, &mn, &mx);
    printf("%s{\"step\":%lld,\"width\":%lld,\"state\":\"%c\",\"head\":%lld,\"N\":%lld,\"real_halt\":%lld,\"reach_left\":%lld,\"reach_right\":%lld}",
           t ? "," : "", tsnap[t], width, 'A' + tq[t], th[t] - tlo[t], N, r, mn - E[t][0], E[t][1] - mx);
  }
  printf("]");
  int sides = getenv("SIDES") ? atoi(getenv("SIDES")) : 3;
  int lmask = 0; const char *le = getenv("LENS");
  if (le) { for (const char *c = le; *c;) { int v = atoi(c); for (int l = 0; l < NL; l++) if (LENS[l] == v) lmask |= 1 << l; while (*c && *c != ',') c++; if (*c) c++; } } else lmask = 15;
  int fmask = 0; const char *fe = getenv("FAMS");
  if (fe) { for (int f = 0; f < NF; f++) { const char *p = strstr(fe, FN[f]); if (p && (p == fe || p[-1] == ',') && (p[strlen(FN[f])] == 0 || p[strlen(FN[f])] == ',')) fmask |= 1 << f; } } else fmask = (1 << NF) - 1;
  printf(",\"zones\":[");
  int first = 1;
  for (int s = 0; s < 2; s++) {
    if (!(sides & (1 << s))) continue;
    for (int l = 0; l < NL; l++) {
      if (!(lmask & (1 << l))) continue;
      int L = LENS[l], wl = L + K;
      const unsigned char *tmpl = tmpls[s]; long long e0 = E[s][s]; N = NT[s]; long long thh = th[s]; int tqq = tq[s];
      // template's own zone word: is it in the table?
      uint64_t ta = 0, tb = 0; for (int i = 0; i < wl; i++) if (tmpl[pos(s, e0, i)]) { if (i < 64) ta |= 1ULL << i; else tb |= 1ULL << (i - 64); }
      long long tcnt = 0; for (long long k = 0; k < WN[s][l]; k++) if (W_[s][l][k].lo == ta && W_[s][l][k].hi == tb) tcnt = W_[s][l][k].cnt;
      printf("%s{\"side\":\"%s\",\"L\":%d,\"head_dist\":%lld,\"distinct\":%lld,\"samples\":%lld,\"tmpl_word\":\"", first ? "" : ",", s ? "R" : "L", L, s ? e0 - th[s] : th[s] - e0, WN[s][l], T[s][l].tot);
      for (int i = 0; i < L; i++) putchar('0' + tmpl[pos(s, e0, i)]);
      printf("\",\"tmpl_word_count\":%lld,\"fam\":{", tcnt); first = 0;
      long long hd = s ? e0 - thh : thh - e0;  // head distance from the outermost 1
      int ff = 1;
      for (int f = 0; f < NF; f++) {
        if (!(fmask & (1 << f))) continue;
        int halts = 0, hz = 0, hb = 0, ho = 0, off = 0, reached = 0, rej = 0, n = 0; long long hsum = 0;
        int poshist[64]; memset(poshist, 0, sizeof poshist); int shist[17]; memset(shist, 0, sizeof shist); int sn[17]; memset(sn, 0, sizeof sn);
        static char hw[20][WMAX + 2]; int nhw = 0;
        if (hd <= wl + 10 + 8 || (f <= 3 && WN[s][l] == 0)) goto done;
        for (int t = 0; t < trials; t++) {
          memcpy(tape, tmpl, SZ);
          unsigned char w[WMAX]; long long e = e0; int fp = -1, dsel = 0;
          if (f <= 3) {
            int ok = 0;
            for (int tries = 0; tries < 200 && !ok; tries++) {
              long long k = draw(s, l, f == 1);
              for (int i = 0; i < wl; i++) w[i] = wbit(W_[s][l][k].lo, W_[s][l][k].hi, i);
              int ds[17], nd = 0;
              for (int d = -8; d <= 8; d++) {  // d > 0: end moves outward
                long long ee = s ? e0 + d : e0 - d; int m = 1;
                for (int i = L; i < wl && m; i++) if (tmpl[pos(s, ee, i)] != w[i]) m = 0;
                if (m) ds[nd++] = d;
              }
              if (nd) { int d = ds[0]; for (int j = 1; j < nd; j++) if (abs(ds[j]) < abs(d) || (abs(ds[j]) == abs(d) && (rnd() & 1))) d = ds[j];
                dsel = d; e = s ? e0 + d : e0 - d; ok = 1; } else rej++;
            }
            if (!ok) continue;
            if (f == 2 || f == 3) for (int j = 0; j < (f == 2 ? 1 : 3); j++) { int i = rnd() % L; w[i] ^= 1; if (fp < 0) fp = i; }
          } else if (f == 4 || f == 6) {
            for (int i = L; i < wl; i++) w[i] = tmpl[pos(s, e0, i)];
            int ok = 0;
            for (int tries = 0; tries < 200 && !ok; tries++) {
              ok = 1;
              for (int i = L - 1; i >= 0 && ok; i--) {
                int c = 0; for (int j = 1; j <= K; j++) c = c * 2 + w[i + j];
                double a0 = f == 4 ? T[s][l].mk[c][0] : T[s][l].mkp[i][c][0], a1 = f == 4 ? T[s][l].mk[c][1] : T[s][l].mkp[i][c][1];
                if (a0 + a1 > 0) w[i] = urand() * (a0 + a1) < a1; else ok = 0;
              }
              if (!ok) rej++;
            }
            if (!ok) continue;
          } else { for (int i = 0; i < L; i++) w[i] = rnd() & 1; w[0] = 1; }
          // clear everything outward of the zone's inner edge on this side, then write the word
          for (int j = L - 1; j >= -20; j--) tape[pos(s, e, j)] = 0;  // the end moves by at most 8 cells
          for (int i = 0; i < L; i++) tape[pos(s, e, i)] = w[i];
          n++;
          sn[dsel + 8]++;
          long long hp = 0, mn, mx; long long r = run(tape, thh, tqq, N, &hp, &mn, &mx);
          long long zin = pos(s, e, L - 1);
          if (s ? mx >= zin : mn <= zin) reached++;
          if (r == -2) off++;
          if (r >= 0) {
            halts++; hsum += r;
            long long dz = s ? e - hp : hp - e;           // distance inward from the fuzzed end
            long long dother = s ? hp - E[s][0] : E[s][1] - hp;  // distance inward from the other end
            shist[dsel + 8]++;
            if (dz < L + 10) hz++; else if (dother < 70) ho++; else hb++;
            if (fp >= 0 && fp < 64) poshist[fp]++;
            if ((f <= 1 || f >= 4) && f != 5 && nhw < 20) { for (int i = 0; i < L; i++) hw[nhw][i] = '0' + w[i]; hw[nhw][L] = 0; nhw++; }
          }
        }
      done:
        printf("%s\"%s\":{\"n\":%d,\"halt\":%d,\"zone\":%d,\"bulk\":%d,\"other\":%d,\"off\":%d,\"reached\":%d,\"rejects\":%d,\"mean_steps\":%lld",
               ff ? "" : ",", FN[f], n, halts, hz, hb, ho, off, reached, rej, halts ? hsum / halts : 0);
        if (f == 2 || f == 3) { printf(",\"fatal_pos\":["); for (int i = 0; i < L; i++) printf("%s%d", i ? "," : "", poshist[i]); printf("]"); }
        if (f <= 3) { printf(",\"shift_n\":["); for (int i = 0; i < 17; i++) printf("%s%d", i ? "," : "", sn[i]); printf("],\"halt_by_shift\":["); for (int i = 0; i < 17; i++) printf("%s%d", i ? "," : "", shist[i]); printf("]"); }
        if (f <= 1 || f == 4 || f == 6) { printf(",\"halt_words\":["); for (int i = 0; i < nhw; i++) printf("%s\"%s\"", i ? "," : "", hw[i]); printf("]"); }
        printf("}"); ff = 0; fflush(stdout);
      }
      printf("}}");
    }
  }
  printf("]}\n");
  return 0;
}
