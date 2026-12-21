// Random N-state, 2-symbol Turing machines from a blank tape.
// Exactly one of the 2N transitions (chosen uniformly) is HALT; every other one is
// uniform over the 4N options (write 0/1) x (move L/R) x (next state 0..N-1).
// Deciders (all exact; hash matches are verified cell by cell):
//   HALT        - reaches an undefined transition
//   CYCLER      - exact configuration repeat (Brent's algorithm)
//   TRANSLATED  - translated cycler: two right-records (or left-records) in the
//                 same state where the tape segment the head used between them
//                 is identical, shifted. Then the run repeats forever, shifted.
// usage: tm N samples budget_multiplier seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint64_t rs;
static inline uint64_t rnd(void) {           // splitmix64
    uint64_t z = (rs += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static inline uint64_t mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static inline uint64_t below(uint64_t n) {    // unbiased uniform in [0,n)
    uint64_t lim = UINT64_MAX - UINT64_MAX % n, r;
    do r = rnd(); while (r >= lim);
    return r % n;
}

enum { HALT, CYCLER, TRANSL, UNDEC };

typedef struct {               // saved record for translated-cycler check
    long idx; int st; long p;  // record index, state, position
    long lo, hi;               // saved tape range
    uint8_t *buf; long cap;
    long ext;                  // furthest excursion back since save (min/max pos)
    int valid;
} Rec;

static uint8_t *tape; static long ORG;
static inline int cell(long p) { return tape[ORG + p]; }

static void save_rec(Rec *r, long idx, int st, long p, long lo, long hi) {
    long n = hi - lo + 1;
    if (n > r->cap) { r->cap = n * 2; r->buf = realloc(r->buf, r->cap); }
    memcpy(r->buf, tape + ORG + lo, n);
    r->idx = idx; r->st = st; r->p = p; r->lo = lo; r->hi = hi; r->ext = p; r->valid = 1;
}
static inline int saved_cell(Rec *r, long q) {
    return (q < r->lo || q > r->hi) ? 0 : r->buf[q - r->lo];
}

int main(int argc, char **argv) {
    long N = atol(argv[1]), S = atol(argv[2]);
    double mult = atof(argv[3]);
    rs = strtoull(argv[4], 0, 10) * 0x2545F4914F6CDD1DULL + 12345;
    long B = (long)(mult * N); if (B < 20000) B = 20000;
    long HALF = getenv("TAPEHALF") ? atol(getenv("TAPEHALF")) : B + 8;
    ORG = HALF;
    tape = calloc(2 * HALF + 16, 1);
    uint8_t *wr = malloc(2 * N), *mvR = malloc(2 * N);
    int32_t *nx = malloc(sizeof(int32_t) * 2 * N);
    uint8_t *used = malloc(2 * N), *vis = malloc(N);
    uint8_t *cbuf = 0; long ccap = 0;
    Rec R = {0}, L = {0};
    long cnt[4] = {0};
    long *dstep = malloc(sizeof(long) * S); long nd = 0;
    // also count how many were decided within 10N steps (budget sensitivity)
    long within10N = 0;

    for (long s = 0; s < S; s++) {
        long hpos = -1;  // halt-free machine   // exactly one HALT transition
        for (long i = 0; i < 2 * N; i++) {
            if (i == hpos) { nx[i] = -1; continue; }
            uint64_t r = below(4 * (uint64_t)N);
            wr[i] = r & 1; mvR[i] = (r >> 1) & 1; nx[i] = (int32_t)(r >> 2);
        }
        memset(used, 0, 2 * N); memset(vis, 0, N); long nused = 0, nvis = 1; vis[0] = 1;
        long ck[5] = {-1,-1,-1,-1,-1}, ckv[5] = {-1,-1,-1,-1,-1}; long lastfresh = 0;
        long pos = 0, lo = 0, hi = 0, t; int st = 0;
        uint64_t h = 0;
        // Brent cycler state
        uint64_t sh = 0; int sst = -1; long spos = 0, slo = 0, shi = 0, snext = 1;
        long nR = 0, nL = 0;
        R.valid = L.valid = 0;
        int res = UNDEC;
        for (t = 0; t < B; t++) {
            // --- record handling (head has just arrived) ---
            if (pos > hi) {
                hi = pos; nR++;
                if (R.valid && st == R.st) {
                    long ext = R.p - R.ext;          // how far left of p1 head went
                    int ok = 1;
                    for (long k = 0; k <= ext; k++)
                        if (cell(pos - k) != saved_cell(&R, R.p - k)) { ok = 0; break; }
                    if (ok) { res = TRANSL; break; }
                }
                if ((nR & (nR - 1)) == 0) save_rec(&R, nR, st, pos, lo, pos);
            } else if (pos < lo) {
                lo = pos; nL++;
                if (L.valid && st == L.st) {
                    long ext = L.ext - L.p;          // how far right of p1 head went
                    int ok = 1;
                    for (long k = 0; k <= ext; k++)
                        if (cell(pos + k) != saved_cell(&L, L.p + k)) { ok = 0; break; }
                    if (ok) { res = TRANSL; break; }
                }
                if ((nL & (nL - 1)) == 0) save_rec(&L, nL, st, pos, pos, hi);
            }
            if (R.valid && pos < R.ext) R.ext = pos;
            if (L.valid && pos > L.ext) L.ext = pos;
            // --- exact cycle check (Brent) ---
            uint64_t key = h ^ mix((uint64_t)st * 2 + 1) ^ mix(((uint64_t)pos << 1) ^ 0xABCDEFULL);
            if (sst == st && key == sh && pos == spos) {
                int ok = 1;                          // verify full tape over [lo,hi]
                for (long q = lo; q <= hi; q++) {
                    int sv = (q < slo || q > shi) ? 0 : cbuf[q - slo];
                    if (cell(q) != sv) { ok = 0; break; }
                }
                if (ok) { res = CYCLER; break; }
            }
            if (t + 1 == snext) {
                snext <<= 1; sh = key; sst = st; spos = pos; slo = lo; shi = hi;
                long n = hi - lo + 1;
                if (n > ccap) { ccap = 2 * n; cbuf = realloc(cbuf, ccap); }
                memcpy(cbuf, tape + ORG + lo, n);
            }
            // --- step ---
            if (pos <= -HALF + 8 || pos >= HALF - 8) { res = UNDEC; break; }
            if (t == N || t == 3*N || t == 10*N || t == 30*N || t == 100*N) {
                int c = t==N?0: t==3*N?1: t==10*N?2: t==30*N?3: 4; ck[c] = nused; ckv[c] = t - lastfresh; }
            int sym = cell(pos);
            long i = 2L * st + sym;
            if (!used[i]) { used[i] = 1; nused++; lastfresh = t; }
            if (!vis[nx[i]]) { vis[nx[i]] = 1; nvis++; }
            if (nx[i] < 0) { res = HALT; break; }
            if (wr[i] != sym) { tape[ORG + pos] = wr[i]; h ^= mix((uint64_t)pos * 0x9E3779B97F4A7C15ULL + 7); }
            pos += mvR[i] ? 1 : -1;
            st = nx[i];
        }
        printf("M %d %ld %ld %ld", res, nused, nvis, t); for (int c = 0; c < 5; c++) printf(" %ld %ld", ck[c], ckv[c]); printf("\n");
        cnt[res]++;
        if (res != UNDEC) { dstep[nd++] = t; if (t <= 10 * N) within10N++; }
        memset(tape + ORG + lo, 0, hi - lo + 1);   // clear visited range (+pos)
        tape[ORG + pos] = 0;
    }
    // median & 99th pct decide step
    int cmp(const void *a, const void *b) { long x = *(long *)a, y = *(long *)b; return (x > y) - (x < y); }
    qsort(dstep, nd, sizeof(long), cmp);
    printf("%ld %ld %ld %ld %ld %ld %ld %ld %ld %ld\n", N, S, B, cnt[HALT], cnt[CYCLER], cnt[TRANSL], cnt[UNDEC],
           nd ? dstep[nd / 2] : -1, nd ? dstep[(long)(nd * 0.99)] : -1, within10N);
    return 0;
}
