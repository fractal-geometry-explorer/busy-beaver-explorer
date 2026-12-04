// fuzzscreen: screen a 6-state 2-symbol machine with random structured tapes.
//
// usage: fuzzscreen MACHINE [TRIALS] [SEED] [WTARGET]
//
// 1. Run MACHINE from blank tape until the visited width reaches WTARGET cells (default 500) or 2e8 steps.
//    The tape at that moment (head, state) is the template.
// 2. The template has two bulk segments: left of the head and right of the head, each keeping a guard of
//    G cells at the tape end and H cells around the head untouched. Each segment is cut into blocks of
//    period p (aligned from its outer end); p is the smallest period whose most frequent block (the "sea")
//    covers within 3% of the best sea fraction for p = 1..8. Blocks other than the sea are "defects".
// 3. Families (each TRIALS trials, run N steps, count halts):
//      real    the template itself (control: must not halt unless the real run halts within N)
//      flip1   one random cell of the bulk flipped
//      flip3   three random cells flipped
//      unif    bulk replaced by uniform random bits
//      iid     bulk blocks redrawn i.i.d. from the segment's empirical block distribution
//      markov  bulk blocks redrawn from the empirical first-order Markov chain of blocks
//      latQ    (Q = 1..6) sea everywhere, defects (types drawn from the empirical defects) placed only at block
//              indices = r mod Q (random r per segment), each lattice point a defect with probability
//              uniform in [0.1, 0.6] per trial
// 4. Also measured on the template itself: gaps between consecutive defects, and for Q = 2..6 the fraction of
//    gaps divisible by Q (a lattice invariant shows as a fraction near 1).
// Env FAMS=i,j,... runs only those families (indices into the list; 12+Q-1 = ctlQ: defects anywhere at
// gaps of at least Q blocks but any residue, with the mean gap of latQ: the control for latQ).
// Env SIDES=1 (left only) or 2 (right only) randomizes one side and keeps the other as in the template.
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

#define SZ (1 << 20)
static unsigned char tape[SZ], tmpl[SZ];

// run from (t, h, q) for at most n steps; returns steps until halt or -1; *hpos gets halt head position
static long long run(unsigned char *t, long long h, int q, long long n, long long *hpos) {
  for (long long i = 0; i < n; i++) {
    int y = t[h];
    int ns = NS[q][y];
    if (ns < 0) { *hpos = h; return i; }
    t[h] = WR[q][y]; h += MV[q][y]; q = ns;
    if (h < 2 || h > SZ - 3) return -2;  // ran off the buffer
  }
  return -1;
}

typedef struct {
  long long a, b;   // cells [a, b)
  int dir;          // +1: blocks start at a going right; -1: blocks end at b going left
  int p, nb;        // period, number of whole blocks
  int sea;          // sea block value (bits, first cell = most significant)
  double seafrac;
  int nt; int types[256]; double tp[256];   // block distribution (value -> prob), all blocks
  int nd; int dtypes[256]; double dp[256];  // defect distribution
  double M[256][256]; int Mn[256];          // markov counts by type index
  double ddens;
  int ngaps; int gapdiv[7];
} seg_t;

static long long bstart(seg_t *s, int i) { return s->dir > 0 ? s->a + (long long)i * s->p : s->b - (long long)(i + 1) * s->p; }
static int bget(unsigned char *t, seg_t *s, int i) { long long o = bstart(s, i); int v = 0; for (int k = 0; k < s->p; k++) v = v * 2 + t[o + k]; return v; }
static void bput(unsigned char *t, seg_t *s, int i, int v) { long long o = bstart(s, i); for (int k = s->p - 1; k >= 0; k--) { t[o + k] = v & 1; v >>= 1; } }

static void analyze(seg_t *s) {
  long long len = s->b - s->a;
  double best[9]; int bestsea[9];
  for (int p = 1; p <= 8; p++) {
    best[p] = -1; bestsea[p] = 0;
    int nb = len / p; if (nb < 4) continue;
    static int cnt[256]; memset(cnt, 0, sizeof cnt);
    s->p = p;
    for (int i = 0; i < nb; i++) cnt[bget(tmpl, s, i)]++;
    int m = 0; for (int v = 1; v < (1 << p); v++) if (cnt[v] > cnt[m]) m = v;
    best[p] = (double)cnt[m] / nb; bestsea[p] = m;
  }
  double bb = -1; for (int p = 1; p <= 8; p++) if (best[p] > bb) bb = best[p];
  int P = 1; for (int p = 1; p <= 8; p++) if (best[p] >= bb - 0.03) { P = p; break; }
  s->p = P; s->nb = len / P; s->sea = bestsea[P]; s->seafrac = best[P] < 0 ? 0 : best[P];
  s->nt = s->nd = 0; s->ngaps = 0; memset(s->gapdiv, 0, sizeof s->gapdiv);
  if (s->nb < 4) { s->nb = 0; return; }
  static int cnt[256], idx[256]; memset(cnt, 0, sizeof cnt);
  for (int i = 0; i < s->nb; i++) cnt[bget(tmpl, s, i)]++;
  int ndef = 0;
  for (int v = 0; v < (1 << P); v++) if (cnt[v]) {
    idx[v] = s->nt; s->types[s->nt] = v; s->tp[s->nt] = (double)cnt[v] / s->nb; s->nt++;
    if (v != s->sea) { s->dtypes[s->nd] = v; s->dp[s->nd] = cnt[v]; s->nd++; ndef += cnt[v]; }
  }
  for (int k = 0; k < s->nd; k++) s->dp[k] /= ndef > 0 ? ndef : 1;
  s->ddens = (double)ndef / s->nb;
  memset(s->M, 0, sizeof s->M); memset(s->Mn, 0, sizeof s->Mn);
  for (int i = 0; i + 1 < s->nb; i++) { int u = idx[bget(tmpl, s, i)], v = idx[bget(tmpl, s, i + 1)]; s->M[u][v]++; s->Mn[u]++; }
  int last = -1;
  for (int i = 0; i < s->nb; i++) if (bget(tmpl, s, i) != s->sea) {
    if (last >= 0) { int g = i - last; s->ngaps++; for (int Q = 2; Q <= 6; Q++) if (g % Q == 0) s->gapdiv[Q]++; }
    last = i;
  }
}

static int pick(double *pr, int n) { double u = urand(), c = 0; for (int k = 0; k < n; k++) { c += pr[k]; if (u < c) return k; } return n - 1; }

static void fill(int fam, seg_t *s) {  // modify tape[] over segment s
  if (s->nb == 0) return;
  long long len = s->b - s->a;
  switch (fam) {
  case 3: for (long long x = s->a; x < s->b; x++) tape[x] = rnd() & 1; break;
  case 4: for (int i = 0; i < s->nb; i++) bput(tape, s, i, s->types[pick(s->tp, s->nt)]); break;
  case 5: {
    int u = pick(s->tp, s->nt);
    for (int i = 0; i < s->nb; i++) {
      bput(tape, s, i, s->types[u]);
      if (s->Mn[u] == 0) { u = pick(s->tp, s->nt); continue; }
      double pr[256]; for (int v = 0; v < s->nt; v++) pr[v] = s->M[u][v] / s->Mn[u];
      u = pick(pr, s->nt);
    }
  } break;
  default: if (fam >= 12) {  // ctlQ: off-lattice control: gaps between defects are Q + (geometric), same mean gap as latQ
    int Q = fam - 11; double d = 0.1 + 0.5 * urand();
    double extra = Q / d - Q;  // mean of the extra part of the gap
    double pc = extra / (1 + extra);  // geometric on {0,1,...} with mean extra
    int i = 0;
    for (int k = 0; k < s->nb; k++) bput(tape, s, k, s->sea);
    i = rnd() % Q;
    while (s->nd > 0 && i < s->nb) {
      bput(tape, s, i, s->dtypes[pick(s->dp, s->nd)]);
      i += Q; while (urand() < pc) i++;
    }
  } else if (fam >= 6) {
    int Q = fam - 5; int r = rnd() % Q; double d = 0.1 + 0.5 * urand();
    for (int i = 0; i < s->nb; i++) {
      int v = s->sea;
      if (s->nd > 0 && i % Q == r && urand() < d) v = s->dtypes[pick(s->dp, s->nd)];
      bput(tape, s, i, v);
    }
  }
  }
  (void)len;
}

static const char *FN[] = {"real", "flip1", "flip3", "unif", "iid", "markov", "lat1", "lat2", "lat3", "lat4", "lat5", "lat6", "ctl1", "ctl2", "ctl3", "ctl4", "ctl5", "ctl6"};
#define NF 18

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage\n"); return 1; }
  const char *M = argv[1]; parse(M);
  int trials = argc > 2 ? atoi(argv[2]) : 50;
  rs = argc > 3 ? strtoull(argv[3], 0, 10) * 2654435761ULL + 88172645463325252ULL : 88172645463325252ULL;
  long long W = argc > 4 ? atoll(argv[4]) : 500;
  long long base = SZ / 2, h = base, lo = base, hi = base; int q = 0;
  long long steps = 0, maxs = 200000000LL;
  memset(tmpl, 0, SZ);
  for (; steps < maxs; steps++) {
    int y = tmpl[h]; int ns = NS[q][y];
    if (ns < 0) { printf("{\"machine\":\"%s\",\"error\":\"halted from blank at %lld\"}\n", M, steps); return 0; }
    tmpl[h] = WR[q][y]; h += MV[q][y]; q = ns;
    if (h < lo) lo = h; if (h > hi) hi = h;
    if (h < 64 || h > SZ - 64) break;
    if (hi - lo + 1 >= W && (steps & 1023) == 0) break;
  }
  long long width = hi - lo + 1;
  int G = 10, H = 10;
  seg_t *S = calloc(2, sizeof(seg_t));
  S[0].a = lo + G; S[0].b = h - H; S[0].dir = 1;
  S[1].a = h + H + 1; S[1].b = hi - G + 1; S[1].dir = -1;
  for (int k = 0; k < 2; k++) { if (S[k].b - S[k].a < 4) { S[k].b = S[k].a; } analyze(&S[k]); }
  long long N = 30 * width * width; if (N < 2000000) N = 2000000; if (N > 30000000) N = 30000000;
  long long bulk = (S[0].b - S[0].a) + (S[1].b - S[1].a);
  printf("{\"machine\":\"%s\",\"snap_step\":%lld,\"width\":%lld,\"state\":\"%c\",\"head\":%lld,\"N\":%lld,\"trials\":%d,\"segs\":[",
         M, steps, width, 'A' + q, h - lo, N, trials);
  for (int k = 0; k < 2; k++) {
    seg_t *s = &S[k];
    printf("%s{\"len\":%lld,\"p\":%d,\"sea\":\"", k ? "," : "", s->b - s->a, s->p);
    for (int j = s->p - 1; j >= 0; j--) putchar('0' + ((s->sea >> j) & 1));
    printf("\",\"seafrac\":%.3f,\"ndefect_types\":%d,\"ddens\":%.3f,\"ngaps\":%d,\"gapdiv\":[", s->seafrac, s->nd, s->ddens, s->ngaps);
    for (int Q = 2; Q <= 6; Q++) printf("%s%.3f", Q > 2 ? "," : "", s->ngaps ? (double)s->gapdiv[Q] / s->ngaps : 0);
    printf("]}");
  }
  printf("],\"fam\":{");
  int fl[NF], nfl = 0;
  const char *fe = getenv("FAMS");
  int sides = getenv("SIDES") ? atoi(getenv("SIDES")) : 3;  // 1: left only, 2: right only
  if (fe) { for (const char *c = fe; *c;) { fl[nfl++] = atoi(c); while (*c && *c != ',') c++; if (*c) c++; } }
  else for (int f = 0; f < 12; f++) fl[nfl++] = f;
  for (int fi = 0; fi < nfl; fi++) {
    int f = fl[fi];
    int halts = 0, hl = 0, hr = 0, hm = 0, off = 0; long long hsum = 0;
    int nt = (f == 0) ? 1 : trials;
    if (bulk < 8 && f > 0) nt = 0;
    if (f >= 6 && S[0].nd == 0 && S[1].nd == 0) nt = 0;
    for (int t = 0; t < nt; t++) {
      memcpy(tape, tmpl, SZ);
      if (f == 1 || f == 2) {
        int k = f == 1 ? 1 : 3;
        for (int j = 0; j < k; j++) {
          long long x = rnd() % bulk;
          long long len0 = S[0].b - S[0].a;
          long long c = x < len0 ? S[0].a + x : S[1].a + (x - len0);
          tape[c] ^= 1;
        }
      } else if (f >= 3) { if (sides & 1) fill(f, &S[0]); if (sides & 2) fill(f, &S[1]); }
      long long hp = 0; long long r = run(tape, h, q, N, &hp);
      if (r == -2) off++;
      if (r >= 0) {
        halts++; hsum += r;
        if (hp < lo + G) hl++; else if (hp > hi - G) hr++; else hm++;
      }
    }
    printf("%s\"%s\":{\"n\":%d,\"halt\":%d,\"left\":%d,\"mid\":%d,\"right\":%d,\"off\":%d,\"mean_steps\":%lld}", fi ? "," : "", FN[f], nt,
           halts, hl, hm, hr, off, halts ? hsum / halts : 0);
    fflush(stdout);
  }
  printf("}}\n");
  return 0;
}
