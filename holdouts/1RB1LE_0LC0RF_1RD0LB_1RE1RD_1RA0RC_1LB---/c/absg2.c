/* absg.c: C port of absgraph2.py (abstract interpretation of the rule-102 tail map G on a finite-key graph).
 * Keys: words of at most F+R class tokens exactly, else (first F tokens, last R tokens).  Regular odd tokens outside
 * the last KE tokens and not directly before 3_0/3_2 merge into a free stretch token S (a.S = S).
 * Usage: absg F R KE [maxround]   env: STOPHALT=1, LR_CKPT (checkpoint dir), CKPT_S (seconds between checkpoints).
 * Semantics follow absgraph.py / absgraph2.py line by line; see those files for the laws. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <signal.h>
#include <unistd.h>
#include <zlib.h>

typedef uint64_t u64;
#define END (-1)
#define TS 0x80              /* the stretch token S */
static int F, R, KE;
static const int BMIN[4] = {8, 5, 6, 7};

static int reps(int sc, int *o) { if (sc < 4) { o[0] = sc + 1; return 1; } o[0] = BMIN[sc - 4]; o[1] = o[0] + 4; return 2; }
static int scls(int n) { return n <= 4 ? n - 1 : 4 + (n % 4); }
static int oddc(int sc) { int r[2]; reps(sc, r); return r[0] & 1; }
static int addc(int sc, int d, int sc2) {      /* bitmask of classes of x + d (+ y) */
    int xs[2], ys[2] = {0, 0}, nx = reps(sc, xs), ny = 1, m = 0;
    if (sc2 >= 0) ny = reps(sc2, ys);
    for (int i = 0; i < nx; i++) for (int j = 0; j < ny; j++) { int v = xs[i] + ys[j] + d; if (v >= 1) m |= 1 << scls(v); }
    return m;
}
static void half_ones(int sc, int minus, int *k0, int *step) {
    int b = sc < 4 ? sc + 1 : BMIN[sc - 4];
    int v = b - minus; *k0 = v >= 0 ? v / 2 : -((-v + 1) / 2); *step = sc < 4 ? 0 : 2;
}
static int sh(int s, int d) { return s == END ? s : s + d; }
static int TOK(int sc, int gap) {
    if (gap < -1 || gap > 13) { fprintf(stderr, "gap out of range %d\n", gap); exit(5); }
    return (sc << 4) | (gap + 2);
}
static int tsc(int t) { return t >> 4; }
static int tgap(int t) { return (t & 15) - 2; }
static int isS(int t) { return (t & 0x80) != 0; }
static int regular(int t) { return !isS(t) && tgap(t) == 3 && oddc(tsc(t)); }
#define ONE ((0 << 4) | 5)

/* ---------------- generic containers */
typedef struct { int *a; int n, cap; } Vec;
static void vpush(Vec *v, int x) { if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 8; v->a = realloc(v->a, v->cap * sizeof(int)); } v->a[v->n++] = x; }
static void vfree(Vec *v) { free(v->a); v->a = 0; v->n = v->cap = 0; }

typedef struct { int *a; int n, cap; } ISet;     /* open addressing, -1 empty; cap 0 or power of 2 */
static inline unsigned ih(int x) { return (unsigned)x * 2654435761u; }
static int iset_has(const ISet *s, int x) {
    if (!s->cap) return 0;
    unsigned m = s->cap - 1, i = ih(x) & m;
    while (s->a[i] != -1) { if (s->a[i] == x) return 1; i = (i + 1) & m; }
    return 0;
}
static int iset_add(ISet *s, int x);
static void iset_grow(ISet *s) {
    int oc = s->cap, *oa = s->a;
    s->cap = oc ? 2 * oc : 4; s->a = malloc(s->cap * sizeof(int)); memset(s->a, 0xff, s->cap * sizeof(int)); s->n = 0;
    for (int i = 0; i < oc; i++) if (oa[i] != -1) iset_add(s, oa[i]);
    free(oa);
}
static int iset_add(ISet *s, int x) {
    if (2 * (s->n + 1) > s->cap) iset_grow(s);
    unsigned m = s->cap - 1, i = ih(x) & m;
    while (s->a[i] != -1) { if (s->a[i] == x) return 0; i = (i + 1) & m; }
    s->a[i] = x; s->n++; return 1;
}
static void iset_free(ISet *s) { free(s->a); s->a = 0; s->n = s->cap = 0; }
static Vec iset_vec(const ISet *s) { Vec v = {0}; for (int i = 0; i < s->cap; i++) if (s->a[i] != -1) vpush(&v, s->a[i]); return v; }
static void iset_union(ISet *d, const ISet *s) { for (int i = 0; i < s->cap; i++) if (s->a[i] != -1) iset_add(d, s->a[i]); }
static int cmpint(const void *x, const void *y) { int a = *(const int *)x, b = *(const int *)y; return (a > b) - (a < b); }

typedef struct { u64 a, b; int v; } HE;           /* 128-bit key -> int map, empty a=b=~0 */
typedef struct { HE *t; u64 n, cap; } HMap;
static inline u64 hh(u64 a, u64 b) { u64 h = a * 0x9E3779B97F4A7C15ull ^ (b + 0x632BE59BD9B4E019ull + (a << 6) + (a >> 2)); h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ull; h ^= h >> 32; return h; }
static void hm_init(HMap *m, u64 cap) { m->cap = cap; m->n = 0; m->t = malloc(cap * sizeof(HE)); memset(m->t, 0xff, cap * sizeof(HE)); }
static int hm_get(HMap *m, u64 a, u64 b) {
    u64 i = hh(a, b) & (m->cap - 1);
    while (!(m->t[i].a == ~0ull && m->t[i].b == ~0ull)) { if (m->t[i].a == a && m->t[i].b == b) return m->t[i].v; i = (i + 1) & (m->cap - 1); }
    return -1;
}
static void hm_put(HMap *m, u64 a, u64 b, int v);
static void hm_grow(HMap *m) {
    HE *ot = m->t; u64 oc = m->cap; hm_init(m, oc * 2);
    for (u64 i = 0; i < oc; i++) if (!(ot[i].a == ~0ull && ot[i].b == ~0ull)) hm_put(m, ot[i].a, ot[i].b, ot[i].v);
    free(ot);
}
static void hm_put(HMap *m, u64 a, u64 b, int v) {
    if (2 * (m->n + 1) > m->cap) hm_grow(m);
    u64 i = hh(a, b) & (m->cap - 1);
    while (!(m->t[i].a == ~0ull && m->t[i].b == ~0ull)) { if (m->t[i].a == a && m->t[i].b == b) { m->t[i].v = v; return; } i = (i + 1) & (m->cap - 1); }
    m->t[i].a = a; m->t[i].b = b; m->t[i].v = v; m->n++;
}

/* ---------------- stretch automaton (right to left over regular class tokens) */
/* state bits: 0 L mod 2 (letters), 1 X0 (xor of s at even distance from right end), 2 X1 (odd distance),
   3 all groups 3 mod 4, 4 E0 (letter pairs (2t,2t+1) by distance equal), 5 E1 (pairs (2t+1,2t+2) equal).
   DFAMASK selects which bits are kept (others forced to 0). Leftmost letter of a stretch is always s. */
static int DFAMASK = 0;
static int dfa_init(void) { return (1 << 3) | (1 << 4) | (1 << 5); }   /* empty stretch: vacuous flags */
static int dfa_step(int q, int sc) {   /* prepend regular group of class sc (0:1, 2:3, 5:B1, 7:B3) */
    int k = sc == 0 ? 0 : sc == 2 ? 1 : sc == 5 ? 2 : 3;
    int L = q & 1, X0 = q >> 1 & 1, X1 = q >> 2 & 1, A3 = q >> 3 & 1, E0 = q >> 4 & 1, E1 = q >> 5 & 1;
    int empty = (q & 0x40) != 0;   /* bit 6: stretch empty so far (internal) */
    /* letters prepended right-to-left: c (k times) then s; distance d runs from current length */
    int d = L, prev = empty ? -1 : 1;  /* letter at distance d-1 (leftmost so far): s */
    int lens[8] = {0}; (void)lens;
    for (int i = 0; i <= k; i++) {
        int letter = (i == k) ? 1 : 0;
        if (prev >= 0) {   /* pair (d-1, d) */
            int eq = prev == letter;
            if (((d - 1) & 1) == 0) { if (!eq) E0 = 0; } else { if (!eq) E1 = 0; }
        }
        if (letter) { if (d & 1) X1 ^= 1; else X0 ^= 1; }
        prev = letter; d++;
    }
    L = d & 1;
    if (!(sc == 2 || sc == 7)) A3 = 0;
    q = L | X0 << 1 | X1 << 2 | A3 << 3 | E0 << 4 | E1 << 5;
    return q;
}
static int dfa_mask(int q) { return q & DFAMASK; }
static int qraw[128];   /* not used */

/* ---------------- graph */
typedef struct { uint8_t b[16]; } Key;            /* b[0] = type<<4 | n ; b[1..n] tokens (L: F front then R end) */
typedef struct { int tok, child; } Edge;
typedef struct { Edge *a; int n, cap; } EVec;
static void epush(EVec *v, int tok, int ch) { if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 4; v->a = realloc(v->a, v->cap * sizeof(Edge)); } v->a[v->n].tok = tok; v->a[v->n].child = ch; v->n++; }

typedef struct {
    Key key; int creator; EVec edges; ISet *G; ISet ddeps, gdeps; uint8_t inwork, changed;
} Node;
static Node *N; static int NN, NCAP; static int cur = -1;
static HMap keymap, edgeset, consmemo;
static Vec changed;

static void kpack(const Key *k, u64 *a, u64 *b) { memcpy(a, k->b, 8); memcpy(b, k->b + 8, 8); }
static int ktype(int k) { return N[k].key.b[0] >> 4; }
static int klen(int k) { return N[k].key.b[0] & 15; }
static int length(int ck) { if (ck < 0) return 0; return ktype(ck) == 0 ? klen(ck) : 99; }

static int node_of(const Key *k) {
    u64 a, b; kpack(k, &a, &b);
    int v = hm_get(&keymap, a, b);
    if (v >= 0) return v;
    if (NN == NCAP) { NCAP = NCAP ? 2 * NCAP : 1024; N = realloc(N, NCAP * sizeof(Node)); }
    memset(&N[NN], 0, sizeof(Node)); N[NN].key = *k; N[NN].creator = cur;
    hm_put(&keymap, a, b, NN);
    return NN++;
}
static int key_of(int a, int ck) {
    Key k; memset(&k, 0, sizeof k);
    if (ck < 0) { k.b[0] = 1; k.b[1] = a; return node_of(&k); }
    int n = klen(ck);
    if (ktype(ck) == 0) {
        uint8_t w[17]; w[0] = a; memcpy(w + 1, N[ck].key.b + 1, n);
        if (n + 1 <= F + R) { k.b[0] = n + 1; memcpy(k.b + 1, w, n + 1); }
        else { k.b[0] = (1 << 4) | (F + R); memcpy(k.b + 1, w, F); memcpy(k.b + 1 + F, w + n + 1 - R, R); }
    } else {
        k.b[0] = (1 << 4) | (F + R); k.b[1] = a; memcpy(k.b + 2, N[ck].key.b + 1, F - 1); memcpy(k.b + 1 + F, N[ck].key.b + 1 + F, R);
    }
    return node_of(&k);
}
static int first_tok(int ck) { return N[ck].key.b[1]; }

static int key_with_front(int ck, int newtok) {   /* key of ck with its first key token replaced */
    Key k = N[ck].key; k.b[1] = newtok; return node_of(&k);
}
static int cons(int a, int ck) {
    u64 ma = (u64)a, mb = (u64)(ck + 1);
    int v = hm_get(&consmemo, ma, mb);
    if (v >= 0) return v;
    int k;
    int merged = 0;
    if (regular(a) && ck >= 0 && length(ck) >= KE) {
        int f = first_tok(ck);
        if (f != TOK(2, 0) && f != TOK(2, 2)) {
            merged = 1;
            if (isS(f)) k = key_with_front(ck, 0x80 | dfa_mask(dfa_step(f & 0x7f, tsc(a))));
            else k = key_of(0x80 | dfa_mask(dfa_step(dfa_init() | 0x40, tsc(a))), ck);
        }
    }
    if (!merged) k = key_of(a, ck);
    u64 ea = (u64)k, eb = ((u64)a << 32) | (u64)(uint32_t)(ck + 1);
    if (hm_get(&edgeset, ea, eb) < 0) {
        hm_put(&edgeset, ea, eb, 1); epush(&N[k].edges, a, ck);
        if (!N[k].changed) { N[k].changed = 1; vpush(&changed, k); }
    }
    hm_put(&consmemo, ma, mb, k);
    return k;
}

/* ---------------- abstract G */

static Vec work; static int whead;
static long nev; static long nhalts; static long unc; static int uncq=-1, uncp, uncc, uncw;
typedef struct { int q, p, y; } Halt;
static Halt halts[16];
static int stophalt; static long PEV = 100000;

static void push(int k) { if (!N[k].inwork) { N[k].inwork = 1; vpush(&work, k); } }

/* dec with S expansion; returns snapshot */
static const int ODDT[4] = {(0 << 4) | 5, (2 << 4) | 5, (5 << 4) | 5, (7 << 4) | 5};
static EVec dec(int k) {
    if (cur >= 0) iset_add(&N[k].ddeps, cur);
    EVec out = {0};
    for (int i = 0; i < N[k].edges.n; i++) epush(&out, N[k].edges.a[i].tok, N[k].edges.a[i].child);
    return out;
}
static Vec need(int k) {
    if (cur >= 0) iset_add(&N[k].gdeps, cur);
    if (!N[k].G) { N[k].G = calloc(1, sizeof(ISet)); push(k); }
    return iset_vec(N[k].G);
}

/* word items: tok >= 0, or ONES with (k0, step) encoded as -(1 + k0*4 + step) ; step in {0,2} */
#define ONES(k0, st) (-(1 + (k0) * 4 + (st)))
static ISet ones(int k0, int step, ISet ks) {
    ISet cur_ = ks;
    for (int i = 0; i < k0; i++) { ISet nx = {0}; for (int j = 0; j < cur_.cap; j++) if (cur_.a[j] != -1) iset_add(&nx, cons(ONE, cur_.a[j])); iset_free(&cur_); cur_ = nx; }
    if (step == 0) return cur_;
    ISet res = {0}; iset_union(&res, &cur_);
    Vec seen[256]; int ns = 0;
    while (1) {
        Vec v = iset_vec(&cur_); qsort(v.a, v.n, sizeof(int), cmpint);
        int found = 0;
        for (int i = 0; i < ns && !found; i++) if (seen[i].n == v.n && !memcmp(seen[i].a, v.a, v.n * sizeof(int))) found = 1;
        if (found) { vfree(&v); break; }
        if (ns == 256) { fprintf(stderr, "ones cycle too long\n"); exit(6); }
        seen[ns++] = v;
        for (int s = 0; s < step; s++) { ISet nx = {0}; for (int j = 0; j < cur_.cap; j++) if (cur_.a[j] != -1) iset_add(&nx, cons(ONE, cur_.a[j])); iset_free(&cur_); cur_ = nx; }
        iset_union(&res, &cur_);
    }
    for (int i = 0; i < ns; i++) vfree(&seen[i]);
    iset_free(&cur_);
    return res;
}
static ISet prepend_set(const int *w, int n, ISet ks) {   /* consumes ks */
    ISet out = ks;
    for (int i = n - 1; i >= 0; i--) {
        if (w[i] < 0) { int c = -w[i] - 1; out = ones(c / 4, c % 4, out); }
        else { ISet nx = {0}; for (int j = 0; j < out.cap; j++) if (out.a[j] != -1) iset_add(&nx, cons(w[i], out.a[j])); iset_free(&out); out = nx; }
    }
    return out;
}
static void prepend1(ISet *out, const int *w, int n, int k) {
    ISet ks = {0}; iset_add(&ks, k);
    ISet r = prepend_set(w, n, ks); iset_union(out, &r); iset_free(&r);
}
static int end2(void) { return cons(TOK(1, END), -1); }
static void fz(ISet *out, const int *h, int n, int yr) {
    if (yr < 0) { int last = h[n - 1]; prepend1(out, h, n - 1, cons(TOK(tsc(last), END), -1)); }
    else prepend1(out, h, n, yr);
}
static void tailed(ISet *out, const int *hh_, int n, int rest) {
    if (rest < 0) prepend1(out, hh_, n - 1, cons(hh_[n - 1], -1));
    else prepend1(out, hh_, n, rest);
}
static ISet gg(int y) {
    ISet res = {0}; Vec a = need(y);
    for (int i = 0; i < a.n; i++) { Vec b = need(a.a[i]); for (int j = 0; j < b.n; j++) iset_add(&res, b.a[j]); vfree(&b); }
    vfree(&a); return res;
}
static int HO(int sc, int minus) { int k0, st; half_ones(sc, minus, &k0, &st); if (k0 < 0) { fprintf(stderr, "neg ones\n"); exit(7); } return ONES(k0, st); }
#define FORB(mask, v) for (int v = 0; v < 8; v++) if ((mask) >> v & 1)

static void first(ISet *out, int q, int p, int y) {
    int m = tsc(p), s = tgap(p), om = oddc(m);
    if (om && s == 2) {
        ISet g = gg(y);
        for (int i = 0; i < g.cap; i++) if (g.a[i] != -1) {
            EVec d = dec(g.a[i]);
            for (int j = 0; j < d.n; j++) { int a2 = d.a[j].tok, rest = d.a[j].child;
                FORB(addc(tsc(a2), 1, -1), a3) { int w[2] = {HO(m, 1), TOK(a3, tgap(a2))}; tailed(out, w, 2, rest); } }
            free(d.a);
        }
        iset_free(&g); return;
    }
    if (om && s == 5) {
        Vec g = need(y);
        for (int i = 0; i < g.n; i++) { int w[2] = {HO(m, 1), TOK(1, 3)}; prepend1(out, w, 2, g.a[i]); }
        vfree(&g); return;
    }
    if (!om && s == 5) { int w[3] = {HO(m, 2), ONE, TOK(1, 2)}; prepend1(out, w, 3, y); return; }
    EVec d = dec(y);
    for (int j = 0; j < d.n; j++) {
        int c = d.a[j].tok, yr = d.a[j].child, cm = tsc(c), s0 = tgap(c);
        if (om && s == 0) {
            if (cm == 0) { int w[2] = {HO(m, 1), TOK(0, sh(s0, 2))}; fz(out, w, 2, yr); }
            else FORB(addc(cm, -1, -1), c1) { int w[3] = {HO(m, 1), ONE, TOK(c1, s0)}; fz(out, w, 3, yr); }
        } else if (!om && s == 3 && c == TOK(0, 0)) {
            if (nhalts < 16) { halts[nhalts].q = q; halts[nhalts].p = p; halts[nhalts].y = y; }
            nhalts++;
        } else if (!om && s == 3) {
            if (cm == 0) { int w[3] = {HO(m, 2), ONE, TOK(2, sh(s0, -1))}; fz(out, w, 3, yr); }
            else FORB(addc(cm, -1, -1), c1) { int w[4] = {HO(m, 2), ONE, TOK(2, 0), TOK(c1, s0)}; fz(out, w, 4, yr); }
        } else if (!om && s == 2) {
            if (cm == 0) { int w[2] = {HO(m, 0), TOK(0, sh(s0, 2))}; fz(out, w, 2, yr); }
            else FORB(addc(cm, -1, -1), c1) { int w[3] = {HO(m, 0), ONE, TOK(c1, s0)}; fz(out, w, 3, yr); }
        } else { if (uncq < 0) { uncq = q; uncp = p; uncc = c; uncw = 1; } unc++; }
    }
    free(d.a);
}

static void second(ISet *out, int q, int a, int p, int y) {
    int m = tsc(p), s = tgap(p), pre = HO(tsc(a), 1);
    (void)q;
    if (y < 0) {
        if (s != END) { if (uncq < 0) { uncq = q; uncp = p; uncc = -1; uncw = 3; } unc++; return; }
        FORB(addc(m, 2, -1), m2) { int w[2] = {pre, TOK(m2, 3)}; prepend1(out, w, 2, end2()); }
        return;
    }
    if (s == 3) {
        Vec g = need(y);
        for (int i = 0; i < g.n; i++) FORB(addc(m, 2, -1), m2) { int w[2] = {pre, TOK(m2, 3)}; prepend1(out, w, 2, g.a[i]); }
        vfree(&g); return;
    }
    if (s == 0) {
        ISet g = gg(y);
        for (int i = 0; i < g.cap; i++) if (g.a[i] != -1) {
            EVec d = dec(g.a[i]);
            for (int j = 0; j < d.n; j++) { int a2 = d.a[j].tok, rest = d.a[j].child;
                FORB(addc(tsc(a2), 1, m), v) { int w[2] = {pre, TOK(v, tgap(a2))}; tailed(out, w, 2, rest); } }
            free(d.a);
        }
        iset_free(&g); return;
    }
    EVec d = dec(y);
    for (int j = 0; j < d.n; j++) {
        int c = d.a[j].tok, yr = d.a[j].child, cm = tsc(c), s0 = tgap(c);
        if (s == 2 && cm == 0) {
            if (yr < 0) { FORB(addc(m, 2, -1), m2) { int w[3] = {pre, TOK(m2, 3), TOK(1, 3)}; prepend1(out, w, 3, end2()); } }
            else {
                ISet g = gg(yr);
                for (int i = 0; i < g.cap; i++) if (g.a[i] != -1) {
                    EVec d2 = dec(g.a[i]);
                    for (int jj = 0; jj < d2.n; jj++) { int a2 = d2.a[jj].tok, rest = d2.a[jj].child;
                        FORB(addc(m, 2, -1), m2) FORB(addc(tsc(a2), 1, -1), v) { int w[3] = {pre, TOK(m2, 3), TOK(v, tgap(a2))}; tailed(out, w, 3, rest); } }
                    free(d2.a);
                }
                iset_free(&g);
            }
        } else if (s == 5) {
            FORB(addc(m, 2, -1), m2) {
                if (cm == 0) { int w[3] = {pre, TOK(m2, 3), TOK(2, sh(s0, -1))}; fz(out, w, 3, yr); }
                else FORB(addc(cm, -1, -1), c1) { int w[4] = {pre, TOK(m2, 3), TOK(2, 0), TOK(c1, s0)}; fz(out, w, 4, yr); }
            }
        } else if (s == 2) {
            FORB(addc(m, 2, -1), m2) {
                if (cm == 1) { int w[3] = {pre, TOK(m2, 3), TOK(0, sh(s0, 2))}; fz(out, w, 3, yr); }
                else FORB(addc(cm, -2, -1), c2) { int w[4] = {pre, TOK(m2, 3), ONE, TOK(c2, s0)}; fz(out, w, 4, yr); }
            }
        } else { if (uncq < 0) { uncq = q; uncp = p; uncc = c; uncw = 2; } unc++; }
    }
    free(d.a);
}

static ISet evalG(int q) {
    ISet out = {0};
    EVec d = dec(q);
    for (int i = 0; i < d.n; i++) {
        int a = d.a[i].tok, r = d.a[i].child;
        if (r < 0) {
            int m = tsc(a);
            if (oddc(m)) { int w[2] = {HO(m, 1), TOK(1, 3)}; prepend1(&out, w, 2, end2()); }
            else { int w[1] = {HO(m, 0)}; prepend1(&out, w, 1, end2()); }
        } else if (regular(a)) {
            EVec d2 = dec(r);
            for (int j = 0; j < d2.n; j++) second(&out, q, a, d2.a[j].tok, d2.a[j].child);
            free(d2.a);
        } else first(&out, q, a, r);
    }
    free(d.a);
    return out;
}

/* ---------------- checkpoint */
static ISet reach; static int rnd;
static const char *ckdir; static double ck_every = 300; static double last_ck;
static volatile sig_atomic_t got_term;
static void onterm(int s) { (void)s; got_term = 1; }
static void wr(gzFile f, const void *p, size_t n) { if (n && gzwrite(f, p, n) != (int)n) { fprintf(stderr, "gzwrite failed\n"); exit(8); } }
static void rd(gzFile f, void *p, size_t n) { if (n && gzread(f, p, n) != (int)n) { fprintf(stderr, "short read\n"); exit(9); } }
static void wset(gzFile f, const ISet *s) { Vec v = iset_vec(s); wr(f, &v.n, 4); if (v.n) wr(f, v.a, 4 * v.n); vfree(&v); }
static void rset(gzFile f, ISet *s) { int n; rd(f, &n, 4); int *a = malloc(4 * (n ? n : 1)); rd(f, a, 4 * n); for (int i = 0; i < n; i++) iset_add(s, a[i]); free(a); }
/* checkpoint: keys, edges, G sets, reach, round, counters.  Dependencies and the work queue are rebuilt on resume by
   re-evaluating every node that has a G entry (sound: the fixpoint iteration is monotone). */
static void save(void) {
    if (!ckdir) return;
    char tmp[4096], fin[4096]; snprintf(tmp, sizeof tmp, "%s/state.gz.tmp", ckdir); snprintf(fin, sizeof fin, "%s/state.gz", ckdir);
    gzFile f = gzopen(tmp, "wb1"); if (!f) { perror("ckpt"); exit(8); }
    int hdr[7] = {0x41425349, F, R, KE, NN, rnd, DFAMASK}; wr(f, hdr, sizeof hdr);
    wr(f, &nev, 8); wr(f, &nhalts, 8); wr(f, &unc, 8); wr(f, halts, sizeof halts);
    for (int k = 0; k < NN; k++) {
        wr(f, N[k].key.b, 16); wr(f, &N[k].edges.n, 4); if (N[k].edges.n) wr(f, N[k].edges.a, N[k].edges.n * sizeof(Edge));
        uint8_t hasG = N[k].G != 0; wr(f, &hasG, 1); if (hasG) wset(f, N[k].G);
    }
    wset(f, &reach);
    if (gzclose(f) != Z_OK) { fprintf(stderr, "gzclose failed\n"); exit(8); }
    rename(tmp, fin);
    char pr[4096]; snprintf(pr, sizeof pr, "%s/PROGRESS.tmp", ckdir); FILE *p = fopen(pr, "w");
    fprintf(p, "round %d nodes %d evals %ld work %d reach %d halts %ld unc %ld\n", rnd, NN, nev, work.n - whead, reach.n, nhalts, unc); fclose(p);
    snprintf(fin, sizeof fin, "%s/PROGRESS", ckdir); rename(pr, fin);
    last_ck = time(0);
}
static int load(void) {
    if (!ckdir) return 0;
    char fin[4096]; snprintf(fin, sizeof fin, "%s/state.gz", ckdir);
    if (access(fin, R_OK)) return 0;
    gzFile f = gzopen(fin, "rb"); if (!f) return 0;
    int hdr[7]; rd(f, hdr, sizeof hdr);
    if (hdr[0] != 0x41425349 || hdr[1] != F || hdr[2] != R || hdr[3] != KE || hdr[6] != DFAMASK) { fprintf(stderr, "checkpoint mismatch\n"); exit(9); }
    int nn = hdr[4]; rnd = hdr[5];
    rd(f, &nev, 8); rd(f, &nhalts, 8); rd(f, &unc, 8); rd(f, halts, sizeof halts);
    for (int k = 0; k < nn; k++) {
        Key key; rd(f, key.b, 16); int id = node_of(&key); if (id != k) { fprintf(stderr, "node order\n"); exit(9); }
        int ne; rd(f, &ne, 4);
        Edge *ea = malloc(sizeof(Edge) * (ne ? ne : 1)); rd(f, ea, ne * sizeof(Edge));
        for (int i = 0; i < ne; i++) { epush(&N[k].edges, ea[i].tok, ea[i].child);
            hm_put(&edgeset, (u64)k, ((u64)ea[i].tok << 32) | (u64)(uint32_t)(ea[i].child + 1), 1); }
        free(ea);
        uint8_t hasG; rd(f, &hasG, 1); if (hasG) { N[k].G = calloc(1, sizeof(ISet)); rset(f, N[k].G); }
    }
    rset(f, &reach);
    gzclose(f);
    for (int k = 0; k < NN; k++) if (N[k].G) push(k);
    fprintf(stderr, "resumed: round %d nodes %d evals %ld, re-evaluating %d nodes\n", rnd, NN, nev, work.n - whead);
    return 1;
}

/* ---------------- driver */
static double T0;
static void print_tok(FILE *o, int t) {
    if (isS(t)) { fprintf(o, "S%x", t & 0x7f); return; }
    int sc = tsc(t), g = tgap(t);
    if (sc < 4) fprintf(o, "%d", sc + 1); else fprintf(o, "B%d", sc - 4);
    if (g == END) fprintf(o, "$"); else fprintf(o, "_%d", g);
}
static void print_key(FILE *o, int k) {
    if (k < 0) { fprintf(o, "-"); return; }
    int n = klen(k);
    if (ktype(k) == 0) { fprintf(o, "["); for (int i = 0; i < n; i++) { if (i) fprintf(o, " "); print_tok(o, N[k].key.b[1 + i]); } fprintf(o, "]"); }
    else { fprintf(o, "["); for (int i = 0; i < F; i++) { if (i) fprintf(o, " "); print_tok(o, N[k].key.b[1 + i]); } fprintf(o, " ..");
           for (int i = 0; i < R; i++) { fprintf(o, " "); print_tok(o, N[k].key.b[1 + F + i]); } fprintf(o, "]"); }
}
static ISet splits(int U) {
    ISet out = {0};
    Vec roots = {0}; vpush(&roots, U);
    EVec dU = dec(U);
    for (int i = 0; i < dU.n; i++) { if (regular(dU.a[i].tok) && dU.a[i].child >= 0) vpush(&roots, dU.a[i].child); else iset_add(&out, cons(ONE, U)); }
    free(dU.a);
    for (int ri = 0; ri < roots.n; ri++) {
        int q0 = roots.a[ri];
        ISet seen = {0}; Vec st = {0}; iset_add(&seen, q0); vpush(&st, q0);
        while (st.n) {
            int q = st.a[--st.n];
            EVec d = dec(q);
            for (int i = 0; i < d.n; i++) {
                int a = d.a[i].tok, r = d.a[i].child;
                if (r >= 0 && regular(a)) {
                    EVec d2 = dec(r);
                    for (int j = 0; j < d2.n; j++) {
                        if (regular(d2.a[j].tok) && d2.a[j].child >= 0) { if (iset_add(&seen, d2.a[j].child)) vpush(&st, d2.a[j].child); }
                        else iset_add(&out, q);
                    }
                    free(d2.a);
                } else iset_add(&out, q);
            }
            free(d.a);
        }
        iset_free(&seen); vfree(&st);
    }
    vfree(&roots);
    return out;
}
static long maxnodes;
static void dump_nodes(void) {
    FILE *o = fopen(getenv("DUMP") ? getenv("DUMP") : "nodes.txt", "w");
    for (int k = 0; k < NN; k++) { fprintf(o, "%d %d ", k, N[k].creator); print_key(o, k); fprintf(o, " G=%d E=%d\n", N[k].G ? N[k].G->n : -1, N[k].edges.n); }
    fclose(o);
}
static int run(void) {
    while (whead < work.n) {
        int k = work.a[whead++]; N[k].inwork = 0;
        if (whead > 1000000 && whead * 2 > work.n) { memmove(work.a, work.a + whead, (work.n - whead) * sizeof(int)); work.n -= whead; whead = 0; }
        cur = k; ISet nw = evalG(k); cur = -1; nev++;
        if (!N[k].G) N[k].G = calloc(1, sizeof(ISet));
        int grew = 0;
        for (int i = 0; i < nw.cap; i++) if (nw.a[i] != -1 && iset_add(N[k].G, nw.a[i])) grew = 1;
        iset_free(&nw);
        if (grew) { Vec g = iset_vec(&N[k].gdeps); for (int i = 0; i < g.n; i++) push(g.a[i]); vfree(&g); }
        Vec ch = changed; changed = (Vec){0};
        for (int i = 0; i < ch.n; i++) { int n = ch.a[i]; N[n].changed = 0; Vec dd = iset_vec(&N[n].ddeps); for (int j = 0; j < dd.n; j++) push(dd.a[j]); vfree(&dd); }
        vfree(&ch);
        if (nev % PEV == 0) { fprintf(stderr, "  evals %ld nodes %d work %d halts %ld %.0fs\n", nev, NN, work.n - whead, nhalts, difftime(time(0), T0)); }
        if (stophalt && nhalts) return 1;
        if (maxnodes && NN > maxnodes) { dump_nodes(); exit(4); }
        if (ckdir && (difftime(time(0), last_ck) >= ck_every || got_term)) { save(); if (got_term) exit(3); }
    }
    return 0;
}
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: absg F R KE [maxround]\n"); return 1; }
    F = atoi(argv[1]); R = atoi(argv[2]); KE = atoi(argv[3]);
    int converged = 0;
    int maxround = argc > 4 ? atoi(argv[4]) : 1000000;
    if (F < 1 || R < 1 || F + R > 15) { fprintf(stderr, "bad F R\n"); return 1; }
    stophalt = getenv("STOPHALT") != 0; if (getenv("DFAMASK")) DFAMASK = strtol(getenv("DFAMASK"), 0, 0); if (getenv("MAXNODES")) maxnodes = atol(getenv("MAXNODES")); if (getenv("PEV")) PEV = atol(getenv("PEV"));
    ckdir = getenv("LR_CKPT"); if (getenv("CKPT_S")) ck_every = atof(getenv("CKPT_S"));
    signal(SIGTERM, onterm);
    hm_init(&keymap, 1 << 16); hm_init(&edgeset, 1 << 16); hm_init(&consmemo, 1 << 16);
    T0 = time(0); last_ck = time(0);
    if (!load()) { int start = cons(TOK(1, END), -1); iset_add(&reach, start); }
    while (1) {
        Vec rv = iset_vec(&reach);
        for (int i = 0; i < rv.n; i++) { Vec t = need(rv.a[i]); vfree(&t); }
        run();
        ISet nw = {0};
        for (int i = 0; i < rv.n; i++) {
            Vec g = iset_vec(N[rv.a[i]].G);
            for (int j = 0; j < g.n; j++) { ISet s = splits(g.a[j]); iset_union(&nw, &s); iset_free(&s); }
            vfree(&g);
        }
        vfree(&rv);
        int grown = changed.n > 0;
        rnd++;
        int n0 = reach.n; iset_union(&reach, &nw); iset_free(&nw);
        long nedges = 0, ng = 0; for (int k = 0; k < NN; k++) { nedges += N[k].edges.n; if (N[k].G) ng++; }
        printf("round %d reach %d G %ld nodes %d edges %ld halts %ld unc %ld evals %ld %.0fs\n", rnd, reach.n, ng, NN, nedges, nhalts, unc, nev, difftime(time(0), T0));
        fflush(stdout);
        for (int i = 0; i < nhalts && i < 3; i++) { printf("  HALT at node "); print_key(stdout, halts[i].q); printf(" front "); print_tok(stdout, halts[i].p); printf(" rest "); print_key(stdout, halts[i].y); printf("\n"); }
        if (reach.n == n0 && !grown && whead == work.n) { converged = 1; break; }
        if (rnd >= maxround || (stophalt && nhalts)) break;
    }
    save();
    if (uncq >= 0) { printf("UNC kind %d at ", uncw); print_key(stdout, uncq); printf(" p "); print_tok(stdout, uncp); if (uncc >= 0) { printf(" c "); print_tok(stdout, uncc); } printf("\n"); }
    int fixed = converged && !nhalts;
    printf("%s nodes %d halts %ld unc %ld\n", fixed ? "FIXPOINT" : converged ? "CONVERGED-WITH-HALTS" : "STOPPED", NN, nhalts, unc);
    if (ckdir) { char p[4096]; snprintf(p, sizeof p, "%s/RESULT", ckdir); FILE *f = fopen(p, "w"); fprintf(f, "%s F=%d R=%d KE=%d rounds %d nodes %d halts %ld unc %ld\n", fixed ? "FIXPOINT" : converged ? "CONVERGED-WITH-HALTS" : "STOPPED", F, R, KE, rnd, NN, nhalts, unc); fclose(f); }
    return 0;
}
