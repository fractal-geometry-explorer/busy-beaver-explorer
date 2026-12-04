/* levgram.c: hierarchical grammar of a run's macro-step history (Re-Pair with run rules).
 *
 * Purpose: find nested counter levels automatically.  A machine that runs a stack of counters (odometers, nested
 * countdowns) repeats the same sweeps at every level, with only run lengths changing.  If the history is written
 * in symbols that do not see run lengths, the level structure becomes a small grammar: level j+1 is level j
 * repeated, with a carry in between.
 *
 * 1. Tokens.  The tape is cut into blocks of K cells and run-length coded (a macro machine, as bbtools/macro.py).
 *    One macro step = the head runs through one block.  A step's token is (state, direction, block, kind), kind =
 *    crossed a whole run at once / crossed one block / turned back.  Run lengths are not part of the token.
 * 2. Grammar.  Re-Pair with run rules on the token sequence: repeatedly (a) replace every maximal run X X .. X
 *    (length >= 2) by the run symbol X* and record the exponent, (b) replace the most frequent adjacent pairs
 *    (a batch of pairs with no symbol in common, each at least half as frequent as the best) by new symbols.
 *    Stops when no pair occurs 3 times (LEVGRAM_MINFREQ).  Run symbols forget the exponent in the sequence (so counters with growing
 *    counts still give one rule per level); the exponents are kept per rule for the report.
 * 3. Output (text, one rule per line): base tokens, then rules with their definition, number of uses, depth
 *    (longest chain of rules below it), and for run rules the exponent statistics and first exponents.  Then the
 *    top-level sequence.
 *
 *    Mode s (sweeps): one token per turn of the head instead of per macro step: (state and block at the turn,
 *    direction, number of macro steps since the previous turn).  A sweep that carries through j digits of a
 *    counter crosses about j items more than one that stops at the first, so the sweep sequence of an odometer is
 *    its ruler sequence, whose grammar has one rule per level.
 *    Mode c (carries): one token each time the head arrives at an end of the tape: (end, depth), depth = how many
 *    run-length items, counted from that end, differ from the tape at the previous arrival at the same end.  For
 *    a counter stored at that end, depth is the reach of the carry, so a base-b odometer gives its ruler sequence
 *    (depth d about b^-d of the time), whose grammar has one rule per level.  A bouncing counter gives depth =
 *    whole tape every time.
 *
 * usage: levgram MACHINE K MAXMACRO [m|s|c] [MAXSTEPS_LOG10]
 * Exact macro machine (same tape as direct simulation at macro-step boundaries); step counts in long double.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include "tm.h"

typedef struct { uint32_t b; uint64_t n; } item;
typedef struct { item *a; long len, cap; } stack;
static void push(stack *s, uint32_t b, uint64_t n) {
    if (s->len && s->a[s->len - 1].b == b) { s->a[s->len - 1].n += n; return; }
    if (s->len == s->cap) { s->cap = s->cap ? 2 * s->cap : 1024; s->a = realloc(s->a, s->cap * sizeof(item)); }
    s->a[s->len].b = b; s->a[s->len].n = n; s->len++;
}

static tm_machine M;
static int K;
/* cache: (q, block, d) -> packed result */
typedef struct { int done, kind; uint32_t y; int q2, side; long steps; } tres; /* kind 0 ok, 1 halt, 2 loop */
static tres *cache;

static tres *trans(int q, uint32_t x, int d) {
    tres *r = &cache[((size_t)q * (1u << K) + x) * 2 + (d > 0)];
    if (r->done) return r;
    int c[16]; for (int i = 0; i < K; i++) c[i] = (x >> i) & 1;
    int i = d > 0 ? 0 : K - 1; long n = 0; int qq = q;
    r->kind = 0;
    while (i >= 0 && i < K) {
        if (M.s[qq][c[i]] < 0) { r->kind = 1; n++; break; }
        if (n > 100000) { r->kind = 2; break; }
        int w = M.w[qq][c[i]], mv = M.d[qq][c[i]], ns = M.s[qq][c[i]];
        c[i] = w; i += mv; qq = ns; n++;
    }
    uint32_t y = 0; for (int j = 0; j < K; j++) y |= (uint32_t)c[j] << j;
    r->y = y; r->q2 = qq; r->side = i >= K ? 1 : (i < 0 ? -1 : 0); r->steps = n; r->done = 1;
    return r;
}

/* ---------------- grammar ---------------- */
typedef struct { int32_t a, b; uint64_t tok; int run; long uses; int depth; double len;
                 uint64_t emin, emax; long ecount; double esum; int nfirst; uint32_t first[48]; int ndistinct;
                 uint32_t dv[8]; } rule;
static rule *R; static long nR, capR;
static long newrule(int32_t a, int32_t b, int run) {
    if (nR == capR) { capR = capR ? 2 * capR : 4096; R = realloc(R, capR * sizeof(rule)); }
    memset(&R[nR], 0, sizeof(rule)); R[nR].a = a; R[nR].b = b; R[nR].run = run; R[nR].emin = UINT64_MAX;
    return nR++;
}
static void addexp(rule *r, uint64_t e) {
    if (e < r->emin) r->emin = e;
    if (e > r->emax) r->emax = e;
    r->ecount++; r->esum += (double)e;
    if (r->nfirst < 48) r->first[r->nfirst++] = (uint32_t)(e > 0xffffffffu ? 0xffffffffu : e);
    int f = 0; for (int i = 0; i < r->ndistinct; i++) if (r->dv[i] == e) f = 1;
    if (!f) { if (r->ndistinct < 8) r->dv[r->ndistinct] = (uint32_t)e; if (r->ndistinct < 9) r->ndistinct++; }
}

/* hash maps */
typedef struct { uint64_t key; long val; } hent;
typedef struct { hent *t; long cap, n; } hmap;
static void hinit(hmap *h, long cap) { h->cap = 1; while (h->cap < 2 * cap) h->cap <<= 1; h->t = calloc(h->cap, sizeof(hent)); h->n = 0; }
static inline uint64_t mix(uint64_t x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static long *hget(hmap *h, uint64_t key) { /* key != 0 */
    uint64_t i = mix(key) & (h->cap - 1);
    while (h->t[i].key && h->t[i].key != key) i = (i + 1) & (h->cap - 1);
    if (!h->t[i].key) { h->t[i].key = key; h->t[i].val = 0; h->n++; }
    return &h->t[i].val;
}
static long *hfind(hmap *h, uint64_t key) {
    uint64_t i = mix(key) & (h->cap - 1);
    while (h->t[i].key && h->t[i].key != key) i = (i + 1) & (h->cap - 1);
    return h->t[i].key ? &h->t[i].val : NULL;
}

static int bydesc(const void *x, const void *y) {
    long a = ((const hent *)x)->val, b = ((const hent *)y)->val;
    if (a != b) return a < b ? 1 : -1;
    uint64_t p = ((const hent *)x)->key, q = ((const hent *)y)->key;   /* deterministic order */
    return p < q ? -1 : p > q;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: levgram MACHINE K MAXMACRO [MAXSTEPS_LOG10]\n"); return 1; }
    int fromstdin = !strcmp(argv[1], "-");     /* "-": read the raw tokens (integers) from stdin instead */
    if (!fromstdin && tm_parse(argv[1], &M)) { fprintf(stderr, "bad machine\n"); return 1; }
    K = atoi(argv[2]); long maxmacro = atol(argv[3]);
    int sweeps = argc > 4 && argv[4][0] == 's', carries = argc > 4 && argv[4][0] == 'c';
    item *snap[2] = {0, 0}; long snapn[2] = {0, 0}, snapcap[2] = {0, 0}; int atend = 0;
    long dhist[64] = {0};
    /* lowest index of each stack that may have changed since the last arrival at each end: items below it are
       unchanged, so an arrival compares and copies only from there (otherwise K = 1 runs are quadratic) */
    long lowR = 0, lowL = 0;
    long minfreq = getenv("LEVGRAM_MINFREQ") ? atol(getenv("LEVGRAM_MINFREQ")) : 3;
    long double maxsteps = argc > 5 ? powl(10.0L, atof(argv[5])) : 1e300L;
    if (fromstdin) M.n = 1;
    cache = calloc((size_t)M.n * (1u << K) * 2, sizeof(tres));
    stack L = {0}, Rt = {0};
    const uint64_t INF = UINT64_MAX / 4;
    push(&L, 0, INF); push(&Rt, 0, INF);
    int q = 0, d = 1; long double steps = 0; long ms = 0; const char *why = "maxmacro";
    uint64_t *raw = malloc(sizeof(uint64_t) * (size_t)(maxmacro + 1)); long n = 0; long since = 0;
    /* token id = ((q*2+dir)*3+kind) << K | x  -> dense later */
    if (fromstdin) { unsigned long long v; while (n < maxmacro && scanf("%llu", &v) == 1) raw[n++] = v; ms = n; why = "stdin"; }
    else while (ms < maxmacro) {
        if (steps > maxsteps) { why = "maxsteps"; break; }
        stack *F = d > 0 ? &Rt : &L, *B = d > 0 ? &L : &Rt;
        long lb = L.len - 1, rb = Rt.len - 1;
        if (lb < lowR) lowR = lb;
        if (rb < lowL) lowL = rb;
        item *top = &F->a[F->len - 1]; uint32_t x = top->b;
        tres *r = trans(q, x, d);
        int kind;
        if (r->kind == 1) { steps += r->steps; why = "halt"; raw[n++] = (uint64_t)(((q * 2 + (d > 0)) * 3 + 2) << K | x) | 1ull << 62; break; }
        if (r->kind == 2) { why = "inner-loop"; break; }
        if (r->side == d && r->q2 == q) {        /* the whole run */
            uint64_t c = top->n;
            if (c >= INF / 2) { why = "escape"; break; }
            F->len--; push(B, r->y, c); steps += (long double)r->steps * c; kind = 0;
        } else {
            if (top->n >= INF / 2) { /* blank sentinel: take one */ } else if (--top->n == 0) F->len--;
            steps += r->steps;
            if (r->side == d) { push(B, r->y, 1); kind = 1; }
            else { push(F, r->y, 1); kind = 2; }
            /* re-add the sentinel if we consumed it */
            if (F->len == 0) push(F, 0, INF);
        }
        if (carries) {
            if (L.len - 1 < lowR) lowR = L.len - 1;
            if (Rt.len - 1 < lowL) lowL = Rt.len - 1;
            int nd = r->side != d ? -d : d;           /* direction after the step */
            stack *G = nd > 0 ? &Rt : &L, *H = nd > 0 ? &L : &Rt;
            int now = G->len == 1;
            if (now && !atend) {
                int e = nd > 0;
                long m = H->len, mm = m < snapn[e] ? m : snapn[e];
                long cp = e ? lowR : lowL; if (cp < 0) cp = 0; if (cp > mm) cp = mm;
                while (cp < mm && H->a[cp].b == snap[e][cp].b && H->a[cp].n == snap[e][cp].n) cp++;
                long depth = m - cp;
                if (snapn[e] == 0) depth = 0xfffff;   /* first arrival */
                raw[n++] = (uint64_t)e << 20 | (uint64_t)(depth > 0xfffff ? 0xfffff : depth);
                if (depth < 64) dhist[depth]++;
                if (m > snapcap[e]) { snapcap[e] = 2 * m; snap[e] = realloc(snap[e], snapcap[e] * sizeof(item)); }
                long from = e ? lowR : lowL; if (from < 0) from = 0; if (from > snapn[e]) from = snapn[e];
                memcpy(snap[e] + from, H->a + from, (m - from) * sizeof(item)); snapn[e] = m;
                if (e) lowR = m; else lowL = m;
            }
            atend = now;
        } else if (!sweeps) raw[n++] = (uint64_t)(((q * 2 + (d > 0)) * 3 + kind) << K | x);
        else if (kind == 2) { raw[n++] = (uint64_t)(((q * 2 + (d > 0)) * 3 + kind) << K | x) | (uint64_t)since << 24; since = 0; }
        else since++;
        q = r->q2; if (r->side != d) d = -d;
        ms++;
    }
    printf("# machine %s K %d macro %ld steps %.6Le stop %s\n", argv[1], K, ms, steps, why);
    if (carries) { printf("# depth histogram"); for (int i = 0; i < 64; i++) printf(" %ld", dhist[i]); printf("\n"); }
    int32_t *seq = (int32_t *)raw;   /* dense ids written in place, raw[i] read before seq[i] is written */
    /* dense base ids */
    hmap base; hinit(&base, 1 << 16); long nb = 0;
    for (long i = 0; i < n; i++) { long *v = hget(&base, raw[i] + 1); if (*v == 0) *v = ++nb; seq[i] = (int32_t)(*v - 1); }
    for (long i = 0; i < nb; i++) newrule(-1, -1, 0);
    for (long j = 0; j < base.cap; j++) if (base.t[j].key) {
        uint64_t tok = base.t[j].key - 1; long id = base.t[j].val - 1;
        R[id].a = -2; R[id].tok = tok; R[id].len = 1;
    }
    long n0 = n;
    int round = 0;
    hmap runof; hinit(&runof, n + 1024);     /* symbol -> its run rule */
    while (1) {
        round++;
        /* (a) runs */
        long w = 0;
        hmap runs; hinit(&runs, n / 2 + 1024);
        for (long i = 0; i < n;) {
            long j = i; while (j < n && seq[j] == seq[i]) j++;
            if (j - i >= 2) {
                long *v = hget(&runs, (uint64_t)seq[i] + 1);
                if (!*v) {
                    /* look for an existing run rule of this symbol */
                    long *e = hget(&runof, (uint64_t)seq[i] + 1), id = *e - 1;
                    if (id < 0) { id = newrule(seq[i], -1, 1); R[id].len = R[seq[i]].len; R[id].depth = R[seq[i]].depth + 1; *e = id + 1; }
                    *v = id + 1;
                }
                long id = *v - 1; addexp(&R[id], (uint64_t)(j - i)); R[id].uses++;
                seq[w++] = (int32_t)id;
            } else seq[w++] = seq[i];
            i = j;
        }
        free(runs.t); n = w;
        /* (b) pairs */
        hmap pc; hinit(&pc, n + 1024);
        for (long i = 0; i + 1 < n; i++) { long *v = hget(&pc, ((uint64_t)(uint32_t)seq[i] << 32 | (uint32_t)seq[i + 1]) + 1); (*v)++; }
        long best = 0; for (long j = 0; j < pc.cap; j++) if (pc.t[j].key && pc.t[j].val > best) best = pc.t[j].val;
        if (best < minfreq) { free(pc.t); break; }
        /* candidates with freq >= best/2, sorted descending, disjoint symbols */
        long nc = 0; for (long j = 0; j < pc.cap; j++) if (pc.t[j].key && pc.t[j].val * 2 >= best && pc.t[j].val >= minfreq) nc++;
        hent *cand = malloc(sizeof(hent) * nc); nc = 0;
        for (long j = 0; j < pc.cap; j++) if (pc.t[j].key && pc.t[j].val * 2 >= best && pc.t[j].val >= minfreq) cand[nc++] = pc.t[j];
        qsort(cand, nc, sizeof(hent), bydesc);
        hmap used; hinit(&used, 2 * nc + 16); hmap chosen; hinit(&chosen, nc + 16);
        long nch = 0;
        for (long a = 0; a < nc; a++) {
            uint64_t key = cand[a].key - 1; int32_t x = (int32_t)(key >> 32), y = (int32_t)(key & 0xffffffffu);
            if (hfind(&used, (uint64_t)x + 1) || hfind(&used, (uint64_t)y + 1)) continue;
            *hget(&used, (uint64_t)x + 1) = 1; *hget(&used, (uint64_t)y + 1) = 1;
            long id = newrule(x, y, 0); R[id].len = R[x].len + R[y].len;
            R[id].depth = 1 + (R[x].depth > R[y].depth ? R[x].depth : R[y].depth);
            *hget(&chosen, cand[a].key) = id + 1; nch++;
        }
        free(cand); free(used.t); free(pc.t);
        w = 0;
        for (long i = 0; i < n;) {
            if (i + 1 < n) {
                long *v = hfind(&chosen, ((uint64_t)(uint32_t)seq[i] << 32 | (uint32_t)seq[i + 1]) + 1);
                if (v) { R[*v - 1].uses++; seq[w++] = (int32_t)(*v - 1); i += 2; continue; }
            }
            seq[w++] = seq[i++];
        }
        free(chosen.t); n = w;
        if (round > 100000) break;
    }
    /* output */
    printf("# tokens %ld base %ld rules %ld top %ld rounds %d\n", n0, nb, nR - nb, n, round);
    for (long i = 0; i < nR; i++) {
        rule *r = &R[i];
        if (r->a == -2) {
            if (carries) { printf("T%ld end %c depth %llu base\n", i, (r->tok >> 20) & 1 ? 'R' : 'L',
                                  (unsigned long long)(r->tok & 0xfffff)); continue; }
            uint32_t tok = (uint32_t)(r->tok & 0xffffff); uint32_t x = tok & ((1u << K) - 1); uint32_t hi = tok >> K;
            int kind = hi % 3, qd = hi / 3, qq = qd / 2, dd = qd % 2;
            printf("T%ld %c %c ", i, 'A' + qq, dd ? '>' : '<');
            for (int j = 0; j < K; j++) putchar('0' + ((x >> j) & 1));
            if (r->tok >> 62) printf(" HALT");
            printf(" %s items %llu base\n", kind == 0 ? "run" : kind == 1 ? "one" : kind == 2 ? "turn" : "?",
                   (unsigned long long)((r->tok >> 24) & 0xffffffffffull));
            if (0) printf(" %s\n", kind == 0 ? "run" : kind == 1 ? "one" : kind == 2 ? "turn" : "?");
        } else if (r->run) {
            printf("R%ld = %ld* uses %ld depth %d len %.0f exp min %llu max %llu mean %.3f n %ld distinct %d first",
                   i, (long)r->a, r->uses, r->depth, r->len, (unsigned long long)r->emin, (unsigned long long)r->emax,
                   r->ecount ? r->esum / r->ecount : 0.0, r->ecount, r->ndistinct);
            for (int j = 0; j < r->nfirst; j++) printf(" %u", r->first[j]);
            printf("\n");
        } else printf("R%ld = %ld %ld uses %ld depth %d len %.0f\n", i, (long)r->a, (long)r->b, r->uses, r->depth, r->len);
    }
    printf("TOP");
    for (long i = 0; i < n && i < 2000; i++) printf(" %d", seq[i]);
    printf("%s\n", n > 2000 ? " ..." : "");
    return 0;
}
