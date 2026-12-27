// Exact fates of ALL N-state, 2-symbol Turing machines from a blank tape, N = 2..5.
//
// Weighted tree enumeration.  A node is a partial transition table together with the run from the blank
// tape up to the first undefined transition.  At an undefined transition the children are: HALT, or one of
// 4 x (states used so far, plus one new state) non-halting transitions.  Symmetry is counted, not dropped:
//   * the first transition moves right; its mirror image doubles the multiplicity;
//   * "one new state" stands for all (N - used) unused states, which multiplies the multiplicity.
// So a node with k non-halting transitions and multiplicity m stands for m partial tables, and every full
// machine belongs to exactly one leaf.  The probabilities of the three random models follow from (m, k).
//
// Leaves:
//   HALT    the run reaches the halting transition (halting time recorded);
//   CYCLER  exact repeat of a configuration (Brent's method, verified cell by cell);
//   TRANSL  translated cycler (record-to-record comparison, as in ../src/tm.c);
//   OTHER   none of the above, but the run has made S(N) steps without reaching an undefined transition,
//           so no completion can halt (S(2..5) = 6, 21, 107, 47176870 are proved maximal halting times);
//           with -c CAP, OTHER also needs the cheap deciders to stay silent for CAP steps first;
//   PROVED  (only with -d) a closed n-gram set shows the undefined transitions are never reached.
//
// usage: smalln N [-c detect_steps] [-d] [-t task_depth -i i -m m] [-o out]
//   -c B   keep the loop detectors on for at least B steps of each run before giving up on them
//          (default 4096).  The detectors stay on up to S(N) anyway when N = 5.
//   -d     use the n-gram decider before simulating up to S(N) (N = 5 needs it to finish in hours)
//   -t D -i I -m M   enumerate only the subtrees rooted at depth D whose index is I mod M
//   -o F   write the result table to F (atomically) instead of stdout
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

enum { HALT, CYCLER, TRANSL, OTHER, PROVED, NCLASS };
static const char *CN[NCLASS] = {"halt", "cycler", "translated", "other", "proved"};
static const long SMAX[6] = {0, 1, 6, 21, 107, 47176870};

static int N; static long S, CAP = 4096; static int USE_NGRAM = 0;
static int8_t TW[5][2], TM[5][2], TS[5][2];            // TS = -1: undefined
static uint8_t *tape; static long ORG;
static uint64_t cnt[NCLASS][11];                        // sum of multiplicities by class and k
static uint64_t nodes[NCLASS];
static uint64_t hsteps[64][11];                         // halting: multiplicity by floor(log2(steps)) and k
static long maxhalt = 0; static int8_t maxW[5][2], maxM[5][2], maxS[5][2];
static uint64_t other_by_reason[3];                     // nodes: 0 = step bound reached, 1 = n-gram
static long maxloop = 0; static FILE *DUMP = 0;                                // longest run before a loop verdict

static inline uint64_t mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

typedef struct { int st; long p, lo, hi, ext; uint8_t *buf; long cap; int valid; } Rec;
static inline int saved_cell(const Rec *r, long q) { return (q < r->lo || q > r->hi) ? 0 : r->buf[q - r->lo]; }
static void save_rec(Rec *r, int st, long p, long lo, long hi) {
    long n = hi - lo + 1;
    if (n > r->cap) { r->cap = n * 2; r->buf = realloc(r->buf, r->cap); }
    memcpy(r->buf, tape + ORG + lo, n);
    r->st = st; r->p = p; r->lo = lo; r->hi = hi; r->ext = p; r->valid = 1;
}

typedef struct { long pos, lo, hi, t; int st; } Cfg;

// ---------------------------------------------------------------- n-gram decider ("NGramCPS")
// Abstract a configuration to: state, head symbol, the R cells on each side of the head, and the sets of
// R-grams seen anywhere on the left and on the right.  Close under the machine's steps; when the head moves
// the cell that scrolls in is any symbol c for which the shifted window is a known R-gram.  If the closed set
// never meets an undefined transition, the real run never does either (the real run stays inside the set).
#define NG_MAXR 10
static int ngram_decide(const Cfg *c, int R, long maxcfg) {
    // local config key: st(3 bits) | left R bits | head sym | right R bits ; left bits: nearest cell = low bit
    int W = 1 << R; long K = (long)8 << (2 * R + 1);
    static uint8_t *seen = 0, *Lg = 0, *Rg = 0; static uint32_t *q = 0; static long qcap = 0;
    if (!seen) { seen = malloc((long)8 << (2 * NG_MAXR + 1)); Lg = malloc(1 << NG_MAXR); Rg = malloc(1 << NG_MAXR); }
    memset(seen, 0, K); memset(Lg, 0, W); memset(Rg, 0, W);
    if (qcap < maxcfg + 8) { qcap = maxcfg + 8; q = realloc(q, qcap * sizeof(uint32_t)); }
    long nq = 0;
    // seed from the real configuration: all R-grams of the real tape (padded with zeros), and the local window
    Lg[0] = Rg[0] = 1;
    for (long p = c->lo - 1; p <= c->pos - 1; p++) {           // left grams: cells p, p-1, ..., nearest first
        if (p >= c->pos) break;
        int g = 0; for (int j = 0; j < R; j++) { long qq = p - j; g |= ((qq < c->lo || qq > c->hi) ? 0 : tape[ORG + qq]) << j; }
        // only windows wholly to the left of the head's left window matter, but adding more is sound
        Lg[g] = 1;
    }
    for (long p = c->hi + 1; p >= c->pos + 1; p--) {
        int g = 0; for (int j = 0; j < R; j++) { long qq = p + j; g |= ((qq < c->lo || qq > c->hi) ? 0 : tape[ORG + qq]) << j; }
        Rg[g] = 1;
    }
    int lw = 0, rw = 0;
    for (int j = 0; j < R; j++) {
        long a = c->pos - 1 - j, b = c->pos + 1 + j;
        lw |= ((a < c->lo || a > c->hi) ? 0 : tape[ORG + a]) << j;
        rw |= ((b < c->lo || b > c->hi) ? 0 : tape[ORG + b]) << j;
    }
    uint32_t k0 = ((uint32_t)c->st << (2 * R + 1)) | ((uint32_t)lw << (R + 1)) | ((uint32_t)tape[ORG + c->pos] << R) | rw;
    seen[k0] = 1; q[nq++] = k0;
    int changed = 1;
    while (changed) {
        changed = 0;
        for (long i = 0; i < nq; i++) {                      // re-scan everything until no gram is new
            uint32_t k = q[i];
            int st = k >> (2 * R + 1), l = (k >> (R + 1)) & (W - 1), sy = (k >> R) & 1, r = k & (W - 1);
            if (TS[st][sy] < 0) return 0;                     // might reach an undefined transition
            int w = TW[st][sy], ns = TS[st][sy];
            if (TM[st][sy]) {                                 // move right
                // new left window: written cell becomes nearest; the far left cell drops into the left grams
                int nl = ((l << 1) | w) & (W - 1);
                int dropped = l;                              // the old left window is now a left gram one further out
                // the gram that leaves: old left window l (cells pos-1..pos-R) stays as a gram at distance >= 1
                if (!Lg[dropped]) { Lg[dropped] = 1; changed = 1; }
                int nsy = r & 1; int rr = r >> 1;
                for (int cc = 0; cc < 2; cc++) {
                    int nr = rr | (cc << (R - 1));
                    // the right window after the move is cells pos+2..pos+R+1; it must be a known right gram
                    if (!Rg[nr]) continue;
                    uint32_t nk = ((uint32_t)ns << (2 * R + 1)) | ((uint32_t)nl << (R + 1)) | ((uint32_t)nsy << R) | nr;
                    if (!seen[nk]) { seen[nk] = 1; if (nq >= maxcfg) return 0; q[nq++] = nk; changed = 1; }
                }
            } else {
                int nr = ((r << 1) | w) & (W - 1);
                if (!Rg[r]) { Rg[r] = 1; changed = 1; }
                int nsy = l & 1; int ll = l >> 1;
                for (int cc = 0; cc < 2; cc++) {
                    int nl = ll | (cc << (R - 1));
                    if (!Lg[nl]) continue;
                    uint32_t nk = ((uint32_t)ns << (2 * R + 1)) | ((uint32_t)nl << (R + 1)) | ((uint32_t)nsy << R) | nr;
                    if (!seen[nk]) { seen[nk] = 1; if (nq >= maxcfg) return 0; q[nq++] = nk; changed = 1; }
                }
            }
        }
    }
    return 1;
}

// ---------------------------------------------------------------- backward reasoning
// Start from "state s reads symbol b" for an undefined (s, b), with every other cell unknown, and step the
// machine backwards.  A predecessor through transition (s', b') -> (w, dir, s) needs the cell the head came
// from to hold w now (or be unknown); before the step it held b'.  If every backward path dies within
// BR_DEPTH steps, an undefined transition can only be reached within BR_DEPTH steps of the start of a run,
// and the run in hand is already longer than that.
#define BR_DEPTH 40
#define BR_SPAN (2 * BR_DEPTH + 3)
static long br_budget;
static int br_rec(int st, int pos, int8_t *cells, int depth) {   // 1 = some backward path survives to full depth
    if (depth == BR_DEPTH) return 1;
    if (--br_budget < 0) return 1;
    for (int s2 = 0; s2 < N; s2++) for (int b2 = 0; b2 < 2; b2++) {
        if (TS[s2][b2] != st) continue;
        int from = pos - (TM[s2][b2] ? 1 : -1);
        int8_t old = cells[from];
        if (old >= 0 && old != TW[s2][b2]) continue;
        cells[from] = b2;
        int r = br_rec(s2, from, cells, depth + 1);
        cells[from] = old;
        if (r) return 1;
    }
    return 0;
}
static int backward_decide(void) {
    int8_t cells[BR_SPAN];
    br_budget = 20000;
    for (int s = 0; s < N; s++) for (int b = 0; b < 2; b++) {
        if (TS[s][b] >= 0) continue;
        int reach = 0;                                        // an unused state has no way in: skip quickly
        for (int s2 = 0; s2 < N; s2++) for (int b2 = 0; b2 < 2; b2++) if (TS[s2][b2] == s) reach = 1;
        if (!reach) continue;
        memset(cells, -1, sizeof cells); cells[BR_DEPTH + 1] = b;
        if (br_rec(s, BR_DEPTH + 1, cells, 0)) return 0;
    }
    return 1;
}

// ---------------------------------------------------------------- one run
// Simulate from *c until an undefined transition is under the head (return -1, *c updated) or a verdict.
static Rec RR, RL; static uint8_t *cbuf = 0; static long ccap = 0;
static int run(Cfg *c) {
    long pos = c->pos, lo = c->lo, hi = c->hi, t = c->t; int st = c->st;
    uint64_t h = 0; uint64_t sh = 0; int sst = -1; long spos = 0, slo = 0, shi = 0;
    long t0 = t, snext = 1, nR = 0, nL = 0;
    RR.valid = RL.valid = 0;
    int ng_try = 0; long ng_next = CAP;
    for (;; t++) {
        int sym = tape[ORG + pos];
        if (TS[st][sym] < 0) { c->pos = pos; c->lo = lo; c->hi = hi; c->t = t; c->st = st; return -1; }
        long dt = t - t0;
        if (t >= S && dt >= CAP) {
            other_by_reason[0]++; c->lo = lo; c->hi = hi;
            if (DUMP) { for (int s = 0; s < N; s++) { for (int b = 0; b < 2; b++) { if (TS[s][b] < 0) fprintf(DUMP, "---"); else fprintf(DUMP, "%d%c%c", TW[s][b], TM[s][b] ? 'R' : 'L', 'A' + TS[s][b]); } if (s < N - 1) fprintf(DUMP, "_"); } fprintf(DUMP, " %ld %ld\n", t0, hi - lo + 1); }
            return OTHER;
        }
        if (USE_NGRAM && dt == CAP && t > BR_DEPTH && backward_decide()) { other_by_reason[2]++; c->lo = lo; c->hi = hi; return PROVED; }
        if (USE_NGRAM && dt >= ng_next) {                  // at CAP, 8 CAP, 64 CAP steps, with a larger radius each time
            Cfg cc = {pos, lo, hi, t, st};
            int r0 = ng_try == 0 ? 2 : ng_try == 1 ? 7 : 9, r1 = ng_try == 0 ? 6 : ng_try == 1 ? 8 : NG_MAXR;
            for (int R = r0; R <= r1; R++)
                if (ngram_decide(&cc, R, 4000000)) { other_by_reason[1]++; c->lo = lo; c->hi = hi; return PROVED; }
            ng_try++; ng_next = ng_try < 3 ? ng_next * 8 : (1L << 62);
        }
        if (dt >= 100 * CAP && t < S) {                    // long haul: no loop tests, only the step bound
            // Blocks of 8 cells.  ME[state][entry side][block contents] = what happens from entering the block until
            // leaving it, worked out once per table entry on first use.  Anything unusual inside a block (an undefined
            // transition, or no exit) is left to the plain loop below, which is the reference.
            {
                static struct { uint8_t flag, out, st, exitR; uint32_t n; } ME[5][2][256];   // flag 0 = not yet, 1 = ok, 2 = plain loop
                static uint64_t UNP[256];
                if (!UNP[1]) for (int v = 0; v < 256; v++) { uint64_t x = 0; for (int j = 0; j < 8; j++) if (v >> j & 1) x |= 1ULL << (8 * j); UNP[v] = x; }
                memset(ME, 0, sizeof ME);
                uint8_t *T = tape + ORG;
                for (;;) {
                    // plain steps until the head crosses into a new block (or something happens)
                    int crossed = 0, side = 0;
                    while (t < S) {
                        int sym = T[pos];
                        if (TS[st][sym] < 0) break;
                        long np = pos + (TM[st][sym] ? 1 : -1);
                        T[pos] = TW[st][sym]; st = TS[st][sym]; t++;
                        int cross = (np >> 3) != (pos >> 3);
                        side = np > pos; pos = np;
                        if (pos < lo) lo = pos;
                        if (pos > hi) hi = pos;
                        if (cross) { crossed = 1; break; }
                    }
                    if (!crossed) break;                       // undefined transition under the head, or t == S
                    // block steps: head is on the first (side = 1, moving right) or last (side = 0) cell of a block
                    long q = pos & ~7L;
                    for (;;) {
                        uint64_t x; memcpy(&x, T + q, 8);
                        unsigned v = (unsigned)((x * 0x0102040810204080ULL) >> 56);
                        if (ME[st][side][v].flag == 0) {
                            int cs = st, p = side ? 0 : 7, vv = v, n = 0, fl = 2;
                            while (n <= 10240) {               // 5 states x 8 cells x 256 contents: more steps means no exit
                                int sym = vv >> p & 1;
                                if (TS[cs][sym] < 0) break;
                                vv = (vv & ~(1 << p)) | (TW[cs][sym] << p);
                                p += TM[cs][sym] ? 1 : -1; cs = TS[cs][sym]; n++;
                                if (p < 0 || p > 7) { fl = 1; break; }
                            }
                            ME[st][side][v].flag = fl; ME[st][side][v].out = vv; ME[st][side][v].st = cs; ME[st][side][v].exitR = p > 7; ME[st][side][v].n = n;
                        }
                        if (ME[st][side][v].flag != 1 || t + ME[st][side][v].n > S) break;
                        uint64_t y = UNP[ME[st][side][v].out]; memcpy(T + q, &y, 8);
                        t += ME[st][side][v].n;
                        int ex = ME[st][side][v].exitR, ns = ME[st][side][v].st;
                        if (q < lo) lo = q;
                        if (q + 7 > hi) hi = q + 7;
                        st = ns; side = ex; q += ex ? 8 : -8;
                    }
                    pos = side ? q : q + 7;
                    if (q < lo) lo = q;                        // the range is kept to whole blocks from here on
                    if (q + 7 > hi) hi = q + 7;
                    // the plain loop takes over at the block entry; if it was only the step bound, it ends at once
                }
            }
            t--; continue;                                 // back to the top: undefined transition, or step bound
        }
        // records
        if (pos > hi) {
            hi = pos; nR++;
            if (RR.valid && st == RR.st) {
                long ext = RR.p - RR.ext; int ok = 1;
                for (long k = 0; k <= ext; k++) if (tape[ORG + pos - k] != saved_cell(&RR, RR.p - k)) { ok = 0; break; }
                if (ok) { if (dt > maxloop) maxloop = dt; c->lo = lo; c->hi = hi; return TRANSL; }
            }
            if ((nR & (nR - 1)) == 0) save_rec(&RR, st, pos, lo, pos);
        } else if (pos < lo) {
            lo = pos; nL++;
            if (RL.valid && st == RL.st) {
                long ext = RL.ext - RL.p; int ok = 1;
                for (long k = 0; k <= ext; k++) if (tape[ORG + pos + k] != saved_cell(&RL, RL.p + k)) { ok = 0; break; }
                if (ok) { if (dt > maxloop) maxloop = dt; c->lo = lo; c->hi = hi; return TRANSL; }
            }
            if ((nL & (nL - 1)) == 0) save_rec(&RL, st, pos, pos, hi);
        }
        if (RR.valid && pos < RR.ext) RR.ext = pos;
        if (RL.valid && pos > RL.ext) RL.ext = pos;
        // exact repeat (Brent)
        uint64_t key = h ^ mix((uint64_t)st * 2 + 1) ^ mix(((uint64_t)pos << 1) ^ 0xABCDEFULL);
        if (sst == st && key == sh && pos == spos) {
            int ok = 1;
            for (long q = lo; q <= hi; q++) {
                int sv = (q < slo || q > shi) ? 0 : cbuf[q - slo];
                if (tape[ORG + q] != sv) { ok = 0; break; }
            }
            if (ok) { if (dt > maxloop) maxloop = dt; c->lo = lo; c->hi = hi; return CYCLER; }
        }
        if (dt + 1 == snext) {
            snext <<= 1; sh = key; sst = st; spos = pos; slo = lo; shi = hi;
            long n = hi - lo + 1;
            if (n > ccap) { ccap = 2 * n; cbuf = realloc(cbuf, ccap); }
            memcpy(cbuf, tape + ORG + lo, n);
        }
        // step
        int w = TW[st][sym];
        if (w != sym) { tape[ORG + pos] = w; h ^= mix((uint64_t)pos * 0x9E3779B97F4A7C15ULL + 7); }
        pos += TM[st][sym] ? 1 : -1;
        st = TS[st][sym];
    }
}

// ---------------------------------------------------------------- the tree
static int TD = -1; static long TI = 0, TMOD = 1, task_no = 0;
static uint8_t *sbuf[12]; static long scap[12];

static void leaf(int cls, int k, uint64_t mult) { cnt[cls][k] += mult; nodes[cls]++; }

static void explore(Cfg c, int k, int used, uint64_t mult) {
    // c is at an undefined transition; k non-halting transitions are defined
    if (k == TD) { long me = task_no++; if (me % TMOD != TI) return; }
    int st = c.st, sym = tape[ORG + c.pos];
    if (TD < 0 || k >= TD) {                                  // HALT child (above the task depth: task 0 counts it)
        leaf(HALT, k, mult);
        long hs = c.t + 1; int b = 63 - __builtin_clzl((unsigned long)hs);
        hsteps[b][k] += mult;
        if (hs > maxhalt) { maxhalt = hs; memcpy(maxW, TW, sizeof TW); memcpy(maxM, TM, sizeof TM); memcpy(maxS, TS, sizeof TS); maxS[st][sym] = -2; }
    } else if (TI == 0) {
        leaf(HALT, k, mult);
        long hs = c.t + 1; int b = 63 - __builtin_clzl((unsigned long)hs);
        hsteps[b][k] += mult;
        if (hs > maxhalt) { maxhalt = hs; memcpy(maxW, TW, sizeof TW); memcpy(maxM, TM, sizeof TM); memcpy(maxS, TS, sizeof TS); maxS[st][sym] = -2; }
    }
    long n = c.hi - c.lo + 1;
    if (n > scap[k]) { scap[k] = 2 * n + 64; sbuf[k] = realloc(sbuf[k], scap[k]); }
    memcpy(sbuf[k], tape + ORG + c.lo, n);
    int ns_max = used < N ? used : N - 1;
    for (int ns = 0; ns <= ns_max; ns++) {
        uint64_t m2 = mult * (ns == used ? (uint64_t)(N - used) : 1);
        int u2 = ns == used ? used + 1 : used;
        for (int mv = (k == 0 ? 1 : 0); mv < 2; mv++)
            for (int w = 0; w < 2; w++) {
                uint64_t m3 = m2 * (k == 0 ? 2 : 1);          // mirror image of the first move
                TW[st][sym] = w; TM[st][sym] = mv; TS[st][sym] = ns;
                Cfg d = c;
                int r = run(&d);
                if (r < 0) explore(d, k + 1, u2, m3);
                else if (TD < 0 || k + 1 > TD || (TI == 0)) leaf(r, k + 1, m3);
                // restore the tape
                memset(tape + ORG + d.lo, 0, d.hi - d.lo + 1);
                memcpy(tape + ORG + c.lo, sbuf[k], n);
            }
    }
    TS[st][sym] = -1;
}

static const char *OUT = 0;
static void report(double secs) {
    char tmp[4096]; FILE *f = stdout;
    if (OUT) { snprintf(tmp, sizeof tmp, "%s.tmp", OUT); f = fopen(tmp, "w"); if (!f) { perror(tmp); exit(1); } }
    fprintf(f, "# smalln N=%d S=%ld detect_steps=%ld ngram=%d task_depth=%d task=%ld/%ld seconds=%.1f\n", N, S, CAP, USE_NGRAM, TD, TI, TMOD, secs);
    fprintf(f, "# nodes:"); for (int c = 0; c < NCLASS; c++) fprintf(f, " %s=%llu", CN[c], (unsigned long long)nodes[c]); fprintf(f, "\n");
    fprintf(f, "# nonhalting leaves by proof: step_bound=%llu ngram=%llu backward=%llu ; longest run before a loop verdict=%ld\n",
            (unsigned long long)other_by_reason[0], (unsigned long long)other_by_reason[1], (unsigned long long)other_by_reason[2], maxloop);
    fprintf(f, "# longest halting time=%ld machine=", maxhalt);
    for (int s = 0; s < N; s++) { for (int b = 0; b < 2; b++) { if (maxS[s][b] == -2) fprintf(f, "!!!"); else if (maxS[s][b] < 0) fprintf(f, "---"); else fprintf(f, "%d%c%c", maxW[s][b], maxM[s][b] ? 'R' : 'L', 'A' + maxS[s][b]); } if (s < N - 1) fprintf(f, "_"); }
    fprintf(f, "  (!!! = the halting transition)\n");
    for (int c = 0; c < NCLASS; c++) for (int k = 0; k <= 2 * N; k++) if (cnt[c][k]) fprintf(f, "class %s %d %llu\n", CN[c], k, (unsigned long long)cnt[c][k]);
    for (int b = 0; b < 64; b++) for (int k = 0; k <= 2 * N; k++) if (hsteps[b][k]) fprintf(f, "hlog2 %d %d %llu\n", b, k, (unsigned long long)hsteps[b][k]);
    if (OUT) { fflush(f); fsync(fileno(f)); fclose(f); rename(tmp, OUT); }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: smalln N [-c detect_steps] [-d] [-t depth -i i -m m] [-o out]\n"); return 1; }
    N = atoi(argv[1]); if (N < 1 || N > 5) return 1;
    for (int a = 2; a < argc; a++) {
        if (!strcmp(argv[a], "-c")) CAP = atol(argv[++a]);
        else if (!strcmp(argv[a], "-d")) USE_NGRAM = 1;
        else if (!strcmp(argv[a], "-t")) TD = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-i")) TI = atol(argv[++a]);
        else if (!strcmp(argv[a], "-m")) TMOD = atol(argv[++a]);
        else if (!strcmp(argv[a], "-o")) OUT = argv[++a];
        else if (!strcmp(argv[a], "-D")) DUMP = fopen(argv[++a], "w");   // list the leaves settled only by the step bound
        else if (!strcmp(argv[a], "-S")) S = atol(argv[++a]);   // testing only: a wrong S gives wrong answers
    }
    if (!S) S = SMAX[N];
    long half = (S + CAP + 64) & ~7L; ORG = half; tape = calloc(2 * half + 16, 1);   // ORG is a multiple of 8: blocks are aligned
    memset(TS, -1, sizeof TS);
    Cfg c = {0, 0, 0, 0, 0};
    clock_t t0 = clock();
    explore(c, 0, 1, 1);
    report((double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
