/* gmpmap.c: one GMP engine for the Lean-proved halts-iff maps of tools/sweep/maps.

   It runs bytecode compiled by gmc.py from each map module's own Python source (step, accel, margin and their
   helpers), so no map is ported by hand.  The run loop, the label counts, the closeness statistic and the
   checkpoint file are those of tools/sweep/engine.py (same JSON, so either engine resumes the other's checkpoint).

   usage:
     gmpmap PROG.gmb run [--ckpt FILE.json] [--steps N] [--seconds S] [--every S] [--bits B]
         Iterate from the checkpoint (or START).  Under longrun (LR_CKPT set) the checkpoint defaults to
         $LR_CKPT/<slug>.json, a PROGRESS line is written next to it, SIGTERM saves and exits, and the exit code is
         0 only when the run is finished (halt, stuck, or --steps / --seconds / --bits reached).
     gmpmap PROG.gmb orbit N [--plain] [--ckpt FILE.json]
         Print N iterations, one line each: n, state, label, k (canonical form, see canon()).  --plain uses step
         even when the module has accel.
     gmpmap PROG.gmb eval FUNC    (FUNC = step, accel or margin)
         Read canonical values from stdin, one per line; print FUNC's result for each (or STUCK / ERROR).
     gmpmap PROG.gmb check [FILE.json]
         Exit 0 if the checkpoint (default $LR_CKPT/<slug>.json) loads and its state can be stepped (longrun --verify).
   Build: cc -O2 -o gmpmap gmpmap.c -l:libgmp.so.10   (uses <gmp.h> if present, else the declarations below) */
#define _GNU_SOURCE
#include <errno.h>
#include <limits.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>
#if defined(__has_include)
#if __has_include(<gmp.h>)
#include <gmp.h>
#define HAVE_GMP_H 1
#endif
#endif
#ifndef HAVE_GMP_H
#include "gmpdecl.h"
#endif

/* ------------------------------------------------------------------ errors */
static void die(const char *fmt, ...) {
    va_list ap; va_start(ap, fmt); fprintf(stderr, "gmpmap: "); vfprintf(stderr, fmt, ap); fputc('\n', stderr);
    va_end(ap); exit(2);
}
static void *xmalloc(size_t n) { void *p = malloc(n ? n : 1); if (!p) die("out of memory"); return p; }
static void *xrealloc(void *q, size_t n) { void *p = realloc(q, n ? n : 1); if (!p) die("out of memory"); return p; }
static char *xstrdup(const char *s) { char *p = strdup(s); if (!p) die("out of memory"); return p; }

/* ------------------------------------------------------------------ strings (interned) */
static char **strs; static int nstrs, capstrs;
static int *shash; static int shcap;
static unsigned long hstr(const char *s) { unsigned long h = 1469598103934665603UL; while (*s) h = (h ^ (unsigned char)*s++) * 1099511628211UL; return h; }
static void sh_rebuild(void) {
    free(shash); shcap = shcap ? shcap * 2 : 1024; shash = xmalloc(sizeof(int) * shcap);
    for (int i = 0; i < shcap; i++) shash[i] = -1;
    for (int i = 0; i < nstrs; i++) { unsigned long h = hstr(strs[i]) & (shcap - 1); while (shash[h] >= 0) h = (h + 1) & (shcap - 1); shash[h] = i; }
}
static int intern(const char *s) {
    if (!shcap || nstrs * 2 >= shcap) sh_rebuild();
    unsigned long h = hstr(s) & (shcap - 1);
    while (shash[h] >= 0) { if (!strcmp(strs[shash[h]], s)) return shash[h]; h = (h + 1) & (shcap - 1); }
    if (nstrs == capstrs) { capstrs = capstrs ? capstrs * 2 : 256; strs = xrealloc(strs, sizeof(char *) * capstrs); }
    strs[nstrs] = xstrdup(s); shash[h] = nstrs; return nstrs++;
}

/* ------------------------------------------------------------------ values */

/* ------------------------------------------------------------------ values
   Python semantics with shared immutable objects, as in CPython: an int is a machine word when it fits in a long
   (always, normalized), else a reference-counted GMP integer; a tuple is a reference-counted array of values.
   Copying a value is O(1); an arithmetic result is written in place when its register holds the only reference. */
enum { K_INT, K_NONE, K_BOOL, K_STR, K_TUP, K_FLT };
typedef struct Big { long rc; mpz_t z; struct Big *next; } Big;
struct Val;
typedef struct Tup { long rc; int n, cap; struct Val *it; struct Tup *next; } Tup;
typedef struct Val { int k; int t; long s; Big *b; Tup *u; double f; } Val;

static Big *bfree; static int nbfree;
static Tup *tfree;
static Big *big_new(void) {
    Big *b = bfree;
    if (b) { bfree = b->next; nbfree--; }
    else { b = xmalloc(sizeof(Big)); mpz_init(b->z); }
    b->rc = 1; return b;
}
static void big_drop(Big *b) {
    if (--b->rc) return;
    if (nbfree < 32 && b->z->_mp_alloc < (1 << 18)) { b->next = bfree; bfree = b; nbfree++; }
    else { mpz_clear(b->z); free(b); }
}
static void v_clear(Val *v);
static Tup *tup_new(int n) {
    Tup *u = tfree;
    if (u) tfree = u->next; else { u = xmalloc(sizeof(Tup)); u->cap = 0; u->it = NULL; }
    if (u->cap < n) { u->it = xrealloc(u->it, sizeof(Val) * n); u->cap = n; }
    for (int i = 0; i < n; i++) { u->it[i].k = K_NONE; u->it[i].b = NULL; u->it[i].u = NULL; }
    u->n = n; u->rc = 1; return u;
}
static void tup_drop(Tup *u) {
    if (--u->rc) return;
    for (int i = 0; i < u->n; i++) v_clear(&u->it[i]);
    u->next = tfree; tfree = u;
}
static void v_init(Val *v) { v->k = K_NONE; v->t = 0; v->s = 0; v->b = NULL; v->u = NULL; v->f = 0; }
static void v_clear(Val *v) {
    if (v->b) { Big *b = v->b; v->b = NULL; big_drop(b); }
    if (v->u) { Tup *u = v->u; v->u = NULL; tup_drop(u); }
    v->k = K_NONE;
}
static inline void v_set(Val *d, const Val *s) {
    if (!(d->b || d->u || s->b || s->u)) { d->k = s->k; d->t = s->t; d->s = s->s; d->f = s->f; return; }
    if (d == s) return;
    Val t = *s;
    if (t.b) t.b->rc++;
    if (t.u) t.u->rc++;
    v_clear(d); *d = t;
}
static void v_none(Val *d) { v_clear(d); }
static void v_bool(Val *d, int b) { if (d->b || d->u) v_clear(d); d->k = K_BOOL; d->t = b != 0; }
static void v_str(Val *d, int id) { if (d->b || d->u) v_clear(d); d->k = K_STR; d->t = id; }
static inline void v_small(Val *d, long x) { if (d->b || d->u) v_clear(d); d->k = K_INT; d->s = x; }
static void v_flt(Val *d, double x) { if (d->b || d->u) v_clear(d); d->k = K_FLT; d->f = x; }
/* the Big a big result for d is computed in: d's own when unshared (operands may alias it: GMP allows that) */
static Big *big_for(Val *d) {
    if (d->k == K_INT && d->b && d->b->rc == 1) return d->b;
    return big_new();
}
/* install a computed Big in d and normalize (machine word when it fits) */
static void big_put(Val *d, Big *r) {
    if (mpz_fits_slong_p(r->z)) {
        long x = mpz_get_si(r->z);
        if (d->b == r) d->b = NULL;
        big_drop(r);
        v_small(d, x);
        return;
    }
    if (d->b != r) { v_clear(d); d->b = r; }
    d->k = K_INT;
}
static void v_mpz(Val *d, mpz_srcptr z) { Big *r = big_for(d); mpz_set(r->z, z); big_put(d, r); }
static void v_tup(Val *d, Tup *u) { v_clear(d); d->k = K_TUP; d->u = u; }
static int tlen(const Val *v) { return v->u->n; }
static Val *titem(const Val *v, int i) { return &v->u->it[i]; }
/* ------------------------------------------------------------------ program */
enum { CONST, MOV, ADD, SUB, MUL, FDIV, FMOD, SHL, SHR, AND, OR, XOR, MIN, MAX, NEG, NOT, ABS, BL, BOOL, INT, LEN,
       EQ, NE, LT, LE, GT, GE, IS, ISNOT, JMP, JF, JT, TUP, IDX, SLICE, UNPACK, CALL, RET, STUCK, IN, FMT, CYCLE, POW,
       CJF, CJT, IDXD, IND, NOPS };
static const int OPLEN[NOPS] = { /* fixed lengths incl. opcode; 0 = variable */
    [CONST] = 3, [MOV] = 3, [ADD] = 4, [SUB] = 4, [MUL] = 4, [FDIV] = 4, [FMOD] = 4, [SHL] = 4, [SHR] = 4, [AND] = 4,
    [OR] = 4, [XOR] = 4, [MIN] = 4, [MAX] = 4, [NEG] = 3, [NOT] = 3, [ABS] = 3, [BL] = 3, [BOOL] = 3, [INT] = 3,
    [LEN] = 3, [EQ] = 4, [NE] = 4, [LT] = 4, [LE] = 4, [GT] = 4, [GE] = 4, [IS] = 4, [ISNOT] = 4, [JMP] = 2, [JF] = 3,
    [JT] = 3, [TUP] = 0, [IDX] = 4, [SLICE] = 5, [UNPACK] = 0, [CALL] = 0, [RET] = 2, [STUCK] = 2, [IN] = 4,
    [FMT] = 0, [CYCLE] = 4, [POW] = 4, [CJF] = 5, [CJT] = 5, [IDXD] = 4, [IND] = 4};


typedef struct { char *name; int nargs, nregs, ncode; long *code; } Func;
typedef struct { int n; int *k, *v; } Dict;
static Val *consts; static int nconsts;
static Dict *dicts; static int ndicts;
static Func *funcs; static int nfuncs;
static char *slug, *machine; static char **varnames; static int nvars;
static int start_c, f_step = -1, f_accel = -1, f_margin = -1;

static char *unhex(const char *h) {
    if (!strcmp(h, "-")) return xstrdup("");
    size_t n = strlen(h) / 2; char *s = xmalloc(n + 1);
    for (size_t i = 0; i < n; i++) { unsigned x; sscanf(h + 2 * i, "%2x", &x); s[i] = (char)x; }
    s[n] = 0; return s;
}
static mpz_t hexz;
static void set_hex(Val *v, const char *s) {
    int neg = 0; if (*s == '-') { neg = 1; s++; }
    if (mpz_set_str(hexz, s, 16)) die("bad hex number %.40s", s);
    if (neg) mpz_neg(hexz, hexz);
    v_mpz(v, hexz);
}

static void load(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) die("cannot open %s", path);
    size_t cap = 1 << 16; char *line = xmalloc(cap);
#define GETLINE() do { if (getline(&line, &cap, f) < 0) die("truncated %s", path); line[strcspn(line, "\n")] = 0; } while (0)
    char w[64], a[4096];
    GETLINE(); if (strncmp(line, "GMB 1", 5)) die("%s is not a GMB 1 file", path);
    GETLINE(); if (sscanf(line, "slug %4095s", a) != 1) die("slug"); slug = xstrdup(a);
    GETLINE(); if (sscanf(line, "machine %4095s", a) != 1) die("machine"); machine = xstrdup(a);
    GETLINE(); { char *p = line + 5; nvars = (int)strtol(p, &p, 10); varnames = xmalloc(sizeof(char *) * (nvars + 1));
        for (int i = 0; i < nvars; i++) { int off; sscanf(p, " %4095s%n", a, &off); p += off; varnames[i] = unhex(a); } }
    GETLINE(); if (sscanf(line, "start %d", &start_c) != 1) die("start");
    GETLINE(); if (sscanf(line, "entry %d %d %d", &f_step, &f_accel, &f_margin) != 3) die("entry");
    GETLINE(); if (sscanf(line, "consts %d", &nconsts) != 1) die("consts");
    consts = xmalloc(sizeof(Val) * nconsts);
    for (int i = 0; i < nconsts; i++) {
        GETLINE(); Val *v = &consts[i]; v_init(v);
        switch (line[0]) {
        case 'N': v->k = K_NONE; break;
        case 'B': v->k = K_BOOL; v->t = atoi(line + 2); break;
        case 'I': set_hex(v, line + 2); break;
        case 'S': { char *s = unhex(line + 2); v->k = K_STR; v->t = intern(s); free(s); break; }
        case 'F': v->k = K_FLT; v->f = strtod(line + 2, NULL); break;
        case 'T': { char *p = line + 2; int n = (int)strtol(p, &p, 10); Tup *u = tup_new(n);
            for (int j = 0; j < n; j++) { int c = (int)strtol(p, &p, 10); if (c >= i) die("tuple constant order"); v_set(&u->it[j], &consts[c]); }
            v_tup(v, u);
            break; }
        default: die("bad constant line: %s", line);
        }
    }
    GETLINE(); if (sscanf(line, "dicts %d", &ndicts) != 1) die("dicts");
    dicts = xmalloc(sizeof(Dict) * (ndicts + 1));
    for (int i = 0; i < ndicts; i++) {
        GETLINE(); char *p = line; int n = (int)strtol(p, &p, 10); dicts[i].n = n;
        dicts[i].k = xmalloc(sizeof(int) * (n + 1)); dicts[i].v = xmalloc(sizeof(int) * (n + 1));
        for (int j = 0; j < n; j++) { dicts[i].k[j] = (int)strtol(p, &p, 10); dicts[i].v[j] = (int)strtol(p, &p, 10); }
    }
    GETLINE(); if (sscanf(line, "funcs %d", &nfuncs) != 1) die("funcs");
    funcs = xmalloc(sizeof(Func) * nfuncs);
    for (int i = 0; i < nfuncs; i++) {
        Func *fn = &funcs[i];
        GETLINE(); if (sscanf(line, "func %63s %d %d %d", w, &fn->nargs, &fn->nregs, &fn->ncode) != 4) die("func line");
        fn->name = unhex(w);
        /* instructions: first pass reads them; jump targets are instruction indices, converted to offsets */
        long **ins = xmalloc(sizeof(long *) * fn->ncode); int *len = xmalloc(sizeof(int) * fn->ncode); long total = 0;
        for (int j = 0; j < fn->ncode; j++) {
            GETLINE(); long tmp[4096]; int n = 0; char *p = line;
            while (*p) { char *q; long x = strtol(p, &q, 10); if (q == p) break; tmp[n++] = x; p = q; }
            ins[j] = xmalloc(sizeof(long) * n); memcpy(ins[j], tmp, sizeof(long) * n); len[j] = n; total += n;
            int op = (int)tmp[0]; if (op < 0 || op >= NOPS) die("bad opcode %d", op);
            if (OPLEN[op] && OPLEN[op] != n) die("%s: opcode %d has %d fields", fn->name, op, n);
        }
        long *off = xmalloc(sizeof(long) * (fn->ncode + 1)); off[0] = 0;
        for (int j = 0; j < fn->ncode; j++) off[j + 1] = off[j] + len[j];
        fn->code = xmalloc(sizeof(long) * (total + 1)); long pos = 0;
        for (int j = 0; j < fn->ncode; j++) {
            int op = (int)ins[j][0];
            if (op == JMP) ins[j][1] = off[ins[j][1]];
            if (op == JF || op == JT) ins[j][2] = off[ins[j][2]];
            if (op == CJF || op == CJT) ins[j][4] = off[ins[j][4]];
            memcpy(fn->code + pos, ins[j], sizeof(long) * len[j]); pos += len[j]; free(ins[j]);
        }
        fn->ncode = (int)total; free(ins); free(len); free(off);
    }
    GETLINE(); if (strcmp(line, "end")) die("missing end");
    free(line); fclose(f);
}

/* ------------------------------------------------------------------ Python semantics */

/* ------------------------------------------------------------------ Python semantics */
typedef enum { E_OK = 0, E_STUCK = 1, E_ERR = 2 } Res;
static char errmsg[4096];
static Res fail(Res r, const char *fmt, ...) {
    va_list ap; va_start(ap, fmt); vsnprintf(errmsg, sizeof errmsg, fmt, ap); va_end(ap); return r;
}
static int truth(const Val *v) {
    switch (v->k) {
    case K_INT: return v->b ? 1 : v->s != 0;
    case K_BOOL: return v->t;
    case K_STR: return strs[v->t][0] != 0;
    case K_TUP: return v->u->n > 0;
    case K_FLT: return v->f != 0;
    default: return 0;
    }
}
static int intlike(const Val *v) { return v->k == K_INT || v->k == K_BOOL; }
static int issmall(const Val *v) { return v->k == K_BOOL || (v->k == K_INT && !v->b); }
static long smallv(const Val *v) { return v->k == K_BOOL ? v->t : v->s; }
static mpz_t tmpz[4];
/* an mpz view of an int-like value (machine words and bools are copied to a scratch slot) */
static mpz_srcptr zof(const Val *v, int slot) {
    if (v->k == K_INT && v->b) return v->b->z;
    mpz_set_si(tmpz[slot], smallv(v)); return tmpz[slot];
}
static double dof(const Val *v) { return v->k == K_FLT ? v->f : issmall(v) ? (double)smallv(v) : mpz_get_d(v->b->z); }
static int icmp(const Val *a, const Val *b) {
    if (issmall(a) && issmall(b)) { long x = smallv(a), y = smallv(b); return (x > y) - (x < y); }
    return mpz_cmp(zof(a, 0), zof(b, 1));
}
static int v_eq(const Val *a, const Val *b) {
    if (intlike(a) && intlike(b)) return icmp(a, b) == 0;
    if (a->k == K_FLT || b->k == K_FLT) {
        if (!(a->k == K_FLT || intlike(a)) || !(b->k == K_FLT || intlike(b))) return 0;
        return dof(a) == dof(b);
    }
    if (a->k != b->k) return 0;
    switch (a->k) {
    case K_NONE: return 1;
    case K_STR: return a->t == b->t;
    case K_TUP: if (a->u == b->u) return 1; if (tlen(a) != tlen(b)) return 0;
        for (int i = 0; i < tlen(a); i++) if (!v_eq(titem(a, i), titem(b, i))) return 0; return 1;
    default: return 0;
    }
}
static const char *kname(int k) { static const char *n[] = {"int", "None", "bool", "str", "tuple", "float"}; return n[k]; }

/* canonical text form (shared with difftest.py): int hex with sign, 'str', N, T, F, (a,b,...), ~<hex float> */
typedef struct { char *s; size_t n, cap; } Buf;
static void bput(Buf *b, const char *s, size_t n) {
    if (b->n + n + 1 > b->cap) { b->cap = (b->n + n + 1) * 2; b->s = xrealloc(b->s, b->cap); }
    memcpy(b->s + b->n, s, n); b->n += n; b->s[b->n] = 0;
}
static void bputs(Buf *b, const char *s) { bput(b, s, strlen(s)); }
static void bputz(Buf *b, mpz_srcptr z, int base) {
    size_t need = mpz_sizeinbase(z, base) + 3; char *t = xmalloc(need); mpz_get_str(t, base, z); bputs(b, t); free(t);
}
static void bputint(Buf *b, const Val *v, int base) {
    if (v->k == K_INT && v->b) { bputz(b, v->b->z, base); return; }
    long x = smallv(v); char t[40]; unsigned long ux = x < 0 ? 0UL - (unsigned long)x : (unsigned long)x;
    snprintf(t, sizeof t, base == 16 ? "%s%lx" : "%s%lu", x < 0 ? "-" : "", ux); bputs(b, t);
}
static void canon(Buf *b, const Val *v) {
    switch (v->k) {
    case K_INT: bputint(b, v, 16); break;
    case K_NONE: bputs(b, "N"); break;
    case K_BOOL: bputs(b, v->t ? "T" : "F"); break;
    case K_STR: bputs(b, "'"); bputs(b, strs[v->t]); bputs(b, "'"); break;
    case K_FLT: { char t[64]; snprintf(t, sizeof t, "~%a", v->f); bputs(b, t); break; }
    case K_TUP: bputs(b, "("); for (int i = 0; i < tlen(v); i++) { if (i) bputs(b, ","); canon(b, titem(v, i)); } bputs(b, ")"); break;
    }
}
/* Python repr / str, for "%r" / "%s" / "%d" in labels and messages */
static void pyrepr(Buf *b, const Val *v, int isstr) {
    switch (v->k) {
    case K_INT: bputint(b, v, 10); break;
    case K_NONE: bputs(b, "None"); break;
    case K_BOOL: bputs(b, v->t ? "True" : "False"); break;
    case K_STR: if (isstr) bputs(b, strs[v->t]); else { bputs(b, "'"); bputs(b, strs[v->t]); bputs(b, "'"); } break;
    case K_FLT: { char t[64]; snprintf(t, sizeof t, "%.17g", v->f); bputs(b, t); break; }
    case K_TUP:
        bputs(b, "(");
        for (int i = 0; i < tlen(v); i++) { if (i) bputs(b, ", "); pyrepr(b, titem(v, i), 0); }
        if (tlen(v) == 1) bputs(b, ",");
        bputs(b, ")");
        break;
    }
}

/* parse a canonical value; returns pointer past it or NULL */
static const char *parse_canon(const char *p, Val *v) {
    while (*p == ' ') p++;
    if (*p == 'N') { v_none(v); return p + 1; }
    if (*p == 'T') { v_bool(v, 1); return p + 1; }
    if (*p == 'F') { v_bool(v, 0); return p + 1; }
    if (*p == '~') { char *q; v_flt(v, strtod(p + 1, &q)); return q; }
    if (*p == '\'') { const char *q = strchr(p + 1, '\''); if (!q) return NULL; char *s = strndup(p + 1, q - p - 1); v_str(v, intern(s)); free(s); return q + 1; }
    if (*p == '(') {
        p++; Val items[64]; int n = 0;
        while (*p == ' ') p++;
        if (*p != ')') for (;;) {
            if (n == 64) return NULL;
            v_init(&items[n]); p = parse_canon(p, &items[n]); if (!p) return NULL; n++;
            while (*p == ' ') p++;
            if (*p == ',') { p++; continue; }
            if (*p == ')') break;
            return NULL;
        }
        Tup *u = tup_new(n); for (int i = 0; i < n; i++) u->it[i] = items[i];
        v_tup(v, u); return p + 1;
    }
    const char *q = p; if (*q == '-') q++;
    const char *r = q; while ((*r >= '0' && *r <= '9') || (*r >= 'a' && *r <= 'f')) r++;
    if (r == q) return NULL;
    char *s = strndup(p, r - p); set_hex(v, s); free(s); return r;
}

/* ------------------------------------------------------------------ cycle_accel (maps/_cycle.py) */
#define LMAX 8
typedef struct { int nc; int *op; long *c; int has_rhs; int tag2; int nf; long *fc; int *nco; int **ci; long **ck; } Rule;
typedef struct { int tag; int nr; Rule *r; } TagRules;
typedef struct { int ntags; TagRules *t; } RuleSet;
static RuleSet *rulesets; static int *ruleset_const; static int nrulesets;
static long smalllong(const Val *v) {
    if (!issmall(v) || v->k != K_INT) die("cycle rules: constant not a small int");
    return v->s;
}
static RuleSet *get_rules(int cidx) {
    for (int i = 0; i < nrulesets; i++) if (ruleset_const[i] == cidx) return &rulesets[i];
    rulesets = xrealloc(rulesets, sizeof(RuleSet) * (nrulesets + 1)); ruleset_const = xrealloc(ruleset_const, sizeof(int) * (nrulesets + 1));
    RuleSet *rs = &rulesets[nrulesets]; ruleset_const[nrulesets++] = cidx;
    const Val *R = &consts[cidx];
    rs->ntags = tlen(R); rs->t = xmalloc(sizeof(TagRules) * tlen(R));
    for (int i = 0; i < tlen(R); i++) {
        const Val *tr = titem(R, i); TagRules *T = &rs->t[i];
        T->tag = titem(tr, 0)->t; const Val *lst = titem(tr, 1); T->nr = tlen(lst); T->r = xmalloc(sizeof(Rule) * (tlen(lst) + 1));
        for (int j = 0; j < tlen(lst); j++) {
            const Val *cr = titem(lst, j); Rule *ru = &T->r[j]; const Val *cc = titem(cr, 0);
            ru->nc = tlen(cc); ru->op = xmalloc(sizeof(int) * (ru->nc + 1)); ru->c = xmalloc(sizeof(long) * (ru->nc + 1));
            for (int q = 0; q < ru->nc; q++) { ru->op[q] = (int)smalllong(titem(titem(cc, q), 0)); ru->c[q] = smalllong(titem(titem(cc, q), 1)); }
            const Val *rhs = titem(cr, 1);
            ru->has_rhs = rhs->k != K_NONE;
            if (ru->has_rhs) {
                ru->tag2 = titem(rhs, 0)->t; const Val *fs = titem(rhs, 1); ru->nf = tlen(fs);
                ru->fc = xmalloc(sizeof(long) * (ru->nf + 1)); ru->nco = xmalloc(sizeof(int) * (ru->nf + 1));
                ru->ci = xmalloc(sizeof(int *) * (ru->nf + 1)); ru->ck = xmalloc(sizeof(long *) * (ru->nf + 1));
                for (int q = 0; q < ru->nf; q++) {
                    const Val *fm = titem(fs, q); ru->fc[q] = smalllong(titem(fm, 0)); const Val *co = titem(fm, 1);
                    ru->nco[q] = tlen(co); ru->ci[q] = xmalloc(sizeof(int) * (ru->nco[q] + 1)); ru->ck[q] = xmalloc(sizeof(long) * (ru->nco[q] + 1));
                    for (int u = 0; u < ru->nco[q]; u++) { ru->ci[q][u] = (int)smalllong(titem(titem(co, u), 0)); ru->ck[q][u] = smalllong(titem(titem(co, u), 1)); }
                }
            }
        }
    }
    return rs;
}
#define MAXN 8
typedef struct { int rows; long c[MAXN]; long v[MAXN][MAXN]; } Aff;
static void addmul_si(mpz_ptr r, mpz_srcptr x, long k) { if (k >= 0) mpz_addmul_ui(r, x, (unsigned long)k); else mpz_submul_ui(r, x, 0UL - (unsigned long)k); }
/* the i >= 0 with conds true at a + i*e: 0 if empty; *hi_inf when unbounded above (maps/_cycle.py _interval) */
static mpz_t cq, cr, ct;
static int interval(const Rule *ru, mpz_t *a, const long *e, int n, mpz_t lo, mpz_t hi, int *hi_inf) {
    mpz_set_ui(lo, 0); *hi_inf = 1;
    for (int j = 0; j < n && j < ru->nc; j++) {
        long c = ru->c[j], ei = e[j];
        if (ru->op[j] == 1) { /* = */
            if (ei == 0) { if (mpz_cmp_si(a[j], c)) return 0; }
            else {
                mpz_set_si(ct, c); mpz_sub(ct, ct, a[j]); mpz_set_si(cr, ei);
                mpz_fdiv_qr(cq, cr, ct, cr);
                if (mpz_sgn(cr) || mpz_sgn(cq) < 0) return 0;
                if (mpz_cmp(cq, lo) > 0) mpz_set(lo, cq);
                if (*hi_inf || mpz_cmp(cq, hi) < 0) { mpz_set(hi, cq); *hi_inf = 0; }
            }
        } else { /* >= */
            if (ei == 0) { if (mpz_cmp_si(a[j], c) < 0) return 0; }
            else if (ei > 0) { /* lo = max(lo, max(0, -((ai - c) // ei))) */
                mpz_set_si(ct, c); mpz_sub(ct, a[j], ct); mpz_fdiv_q_ui(ct, ct, (unsigned long)ei); mpz_neg(ct, ct);
                if (mpz_sgn(ct) < 0) mpz_set_ui(ct, 0);
                if (mpz_cmp(ct, lo) > 0) mpz_set(lo, ct);
            } else {
                mpz_set_si(ct, c); mpz_sub(ct, a[j], ct); mpz_fdiv_q_ui(ct, ct, 0UL - (unsigned long)ei);
                if (*hi_inf || mpz_cmp(ct, hi) < 0) { mpz_set(hi, ct); *hi_inf = 0; }
            }
        }
        if (!*hi_inf && mpz_cmp(lo, hi) > 0) return 0;
    }
    return 1;
}
static TagRules *tag_rules(RuleSet *rs, int tag) {
    for (int i = 0; i < rs->ntags; i++) if (rs->t[i].tag == tag) return &rs->t[i];
    return NULL;
}
/* d := cycle_accel(rules, s): None, or ((tag0,)+y, k*L, label) */
static mpz_t cx[MAXN], cy[MAXN], cx0[MAXN], ca[MAXN], clo, chi, ck, ctt;
static Res cycle_accel(Val *d, int cidx, const Val *s) {
    RuleSet *rs = get_rules(cidx);
    if (s->k != K_TUP || tlen(s) < 1 || titem(s, 0)->k != K_STR) return fail(E_ERR, "cycle_accel: bad state");
    int tag0 = titem(s, 0)->t, n = tlen(s) - 1;
    if (n > MAXN) return fail(E_ERR, "cycle_accel: state too long");
    for (int i = 0; i < n; i++) { if (!intlike(titem(s, 1 + i))) return fail(E_ERR, "cycle_accel: non-int component"); mpz_set(cx0[i], zof(titem(s, 1 + i), 0)); mpz_set(cx[i], cx0[i]); }
    Aff M; M.rows = n;
    for (int i = 0; i < n; i++) { M.c[i] = 0; for (int t = 0; t < n; t++) M.v[i][t] = (i == t); }
    int tag = tag0, xn = n, pt[LMAX], pi[LMAX], np = 0; Aff pm[LMAX];
    v_none(d);
    for (int L = 1; L <= LMAX; L++) {
        TagRules *T = tag_rules(rs, tag); if (!T) return fail(E_ERR, "cycle_accel: KeyError %s", strs[tag]);
        int idx = -1;
        for (int j = 0; j < T->nr && idx < 0; j++) {
            Rule *ru = &T->r[j]; if (ru->nc != xn) continue;
            int ok = 1;
            for (int q = 0; q < xn && ok; q++) ok = ru->op[q] == 1 ? mpz_cmp_si(cx[q], ru->c[q]) == 0 : mpz_cmp_si(cx[q], ru->c[q]) >= 0;
            if (ok) idx = j;
        }
        if (idx < 0) return E_OK;
        Rule *ru = &T->r[idx]; if (!ru->has_rhs) return E_OK;
        if (ru->nf > MAXN) return fail(E_ERR, "cycle_accel: too many forms");
        pt[np] = tag; pi[np] = idx; pm[np] = M; np++;
        Aff M2; M2.rows = ru->nf;
        for (int q = 0; q < ru->nf; q++) {
            long cc = ru->fc[q], vec[MAXN] = {0};
            for (int u = 0; u < ru->nco[q]; u++) { int i = ru->ci[q][u]; long kk = ru->ck[q][u]; cc += kk * M.c[i]; for (int t = 0; t < n; t++) vec[t] += kk * M.v[i][t]; }
            M2.c[q] = cc; for (int t = 0; t < n; t++) M2.v[q][t] = vec[t];
            mpz_set_si(cy[q], ru->fc[q]);
            for (int u = 0; u < ru->nco[q]; u++) addmul_si(cy[q], cx[ru->ci[q][u]], ru->ck[q][u]);
        }
        for (int q = 0; q < ru->nf; q++) mpz_set(cx[q], cy[q]);
        xn = ru->nf; M = M2; tag = ru->tag2;
        if (tag != tag0 || xn != n) continue;
        int ident = 1; for (int i = 0; i < n && ident; i++) for (int t = 0; t < n; t++) if (M.v[i][t] != (i == t)) { ident = 0; break; }
        if (!ident) continue;
        long dd[MAXN]; int any = 0; for (int i = 0; i < n; i++) { dd[i] = M.c[i]; if (dd[i]) any = 1; }
        if (!any) continue;
        int kinf = 1;
        for (int p = 0; p < np; p++) {
            Aff *Mj = &pm[p]; long e[MAXN];
            for (int r = 0; r < Mj->rows; r++) {
                mpz_set_si(ca[r], Mj->c[r]);
                for (int t = 0; t < n; t++) addmul_si(ca[r], cx0[t], Mj->v[r][t]);
                long ee = 0; for (int t = 0; t < n; t++) ee += Mj->v[r][t] * dd[t]; e[r] = ee;
            }
            TagRules *Tj = tag_rules(rs, pt[p]);
            for (int i2 = 0; i2 <= pi[p]; i2++) {
                Rule *r2 = &Tj->r[i2]; if (r2->nc != Mj->rows) continue;
                int hinf, ok = interval(r2, ca, e, Mj->rows, clo, chi, &hinf);
                if (i2 == pi[p]) {
                    if (!ok) return fail(E_ERR, "cycle_accel: TypeError (empty interval for the rule taken)");
                    if (!hinf) { mpz_add_ui(ctt, chi, 1); if (kinf || mpz_cmp(ctt, ck) < 0) { mpz_set(ck, ctt); kinf = 0; } }
                } else if (ok) { if (kinf || mpz_cmp(clo, ck) < 0) { mpz_set(ck, clo); kinf = 0; } }
            }
        }
        if (kinf) return fail(E_ERR, "cycle repeats forever (RuntimeError in _cycle.py)");
        if (mpz_cmp_ui(ck, 2) < 0) return E_OK;
        Tup *st = tup_new(n + 1); v_str(&st->it[0], tag0);
        for (int i = 0; i < n; i++) { mpz_set(ctt, cx0[i]); addmul_si(ctt, ck, dd[i]); v_mpz(&st->it[i + 1], ctt); }
        Tup *res = tup_new(3);
        v_tup(&res->it[0], st);
        mpz_mul_ui(ctt, ck, (unsigned long)L); v_mpz(&res->it[1], ctt);
        Buf b = {0}; bputs(&b, "cyc:");
        for (int p = 0; p < np; p++) { char t[32]; if (p) bputs(&b, "/"); bputs(&b, strs[pt[p]]); snprintf(t, sizeof t, "%d", pi[p]); bputs(&b, t); }
        v_str(&res->it[2], intern(b.s)); free(b.s);
        v_tup(d, res);
        return E_OK;
    }
    return E_OK;
}
static void cycle_init(void) {
    for (int i = 0; i < MAXN; i++) { mpz_init(cx[i]); mpz_init(cy[i]); mpz_init(cx0[i]); mpz_init(ca[i]); }
    mpz_init(clo); mpz_init(chi); mpz_init(ck); mpz_init(ctt); mpz_init(cq); mpz_init(cr); mpz_init(ct);
}

/* ------------------------------------------------------------------ interpreter */
static int depth;
static Res call(int fi, Val *ret, Val **args, int nargs);

static Res fmt_op(Val *d, const char *f, Val *r, long *regs, int n) {
    Buf b = {0}; bputs(&b, ""); int ai = 0;
    for (const char *p = f; *p; p++) {
        if (*p != '%') { bput(&b, p, 1); continue; }
        p++;
        if (*p == '%') { bputs(&b, "%"); continue; }
        if (ai >= n) { free(b.s); return fail(E_ERR, "format: not enough arguments"); }
        long x = regs[ai++]; Val *v = x >= 0 ? &r[x] : &consts[-1 - x];
        if (*p == 'd') {
            if (!intlike(v)) { free(b.s); return fail(E_ERR, "format %%d of %s", kname(v->k)); }
            bputint(&b, v, 10);
        } else if (*p == 's') pyrepr(&b, v, 1);
        else if (*p == 'r') pyrepr(&b, v, 0);
        else { free(b.s); return fail(E_ERR, "format %%%c unsupported", *p); }
    }
    if (ai != n) { free(b.s); return fail(E_ERR, "format: too many arguments"); }
    v_str(d, intern(b.s)); free(b.s); return E_OK;
}

static Res binop(int op, Val *d, Val *a, Val *b) {
    if (issmall(a) && issmall(b)) {
        long x = smallv(a), y = smallv(b), z;
        switch (op) {
        case ADD: if (!__builtin_add_overflow(x, y, &z)) { v_small(d, z); return E_OK; } break;
        case SUB: if (!__builtin_sub_overflow(x, y, &z)) { v_small(d, z); return E_OK; } break;
        case MUL: if (!__builtin_mul_overflow(x, y, &z)) { v_small(d, z); return E_OK; } break;
        case FDIV: if (y == 0) return fail(E_ERR, "ZeroDivisionError");
            if (!(x == LONG_MIN && y == -1)) { z = x / y; if ((x % y != 0) && ((x < 0) != (y < 0))) z--; v_small(d, z); return E_OK; } break;
        case FMOD: if (y == 0) return fail(E_ERR, "ZeroDivisionError");
            if (y == -1) { v_small(d, 0); return E_OK; }
            z = x % y; if (z != 0 && ((z < 0) != (y < 0))) z += y; v_small(d, z); return E_OK;
        case SHL: if (y < 0) return fail(E_ERR, "negative shift");
            if (x == 0) { v_small(d, 0); return E_OK; }
            if (y < 62 && x > -(1L << (62 - y)) && x < (1L << (62 - y))) { v_small(d, x * (1L << y)); return E_OK; } break;
        case SHR: if (y < 0) return fail(E_ERR, "negative shift");
            v_small(d, y >= 63 ? (x < 0 ? -1 : 0) : (x >> y)); return E_OK;
        case AND: if (a->k == K_BOOL && b->k == K_BOOL) v_bool(d, x & y); else v_small(d, x & y); return E_OK;
        case OR: if (a->k == K_BOOL && b->k == K_BOOL) v_bool(d, x | y); else v_small(d, x | y); return E_OK;
        case XOR: if (a->k == K_BOOL && b->k == K_BOOL) v_bool(d, x ^ y); else v_small(d, x ^ y); return E_OK;
        default: break;
        }
    }
    if (op == ADD && a->k == K_STR && b->k == K_STR) {
        size_t la = strlen(strs[a->t]), lb = strlen(strs[b->t]); char *s = xmalloc(la + lb + 1);
        memcpy(s, strs[a->t], la); memcpy(s + la, strs[b->t], lb + 1); v_str(d, intern(s)); free(s); return E_OK;
    }
    if (op == ADD && a->k == K_TUP && b->k == K_TUP) {
        Tup *u = tup_new(tlen(a) + tlen(b));
        for (int i = 0; i < tlen(a); i++) v_set(&u->it[i], titem(a, i));
        for (int i = 0; i < tlen(b); i++) v_set(&u->it[tlen(a) + i], titem(b, i));
        v_tup(d, u); return E_OK;
    }
    if (a->k == K_FLT || b->k == K_FLT) {
        if (!(a->k == K_FLT || intlike(a)) || !(b->k == K_FLT || intlike(b))) return fail(E_ERR, "float op on %s, %s", kname(a->k), kname(b->k));
        double x = dof(a), y = dof(b), z;
        switch (op) { case ADD: z = x + y; break; case SUB: z = x - y; break; case MUL: z = x * y; break;
            default: return fail(E_ERR, "float operator unsupported"); }
        v_flt(d, z); return E_OK;
    }
    if (!intlike(a) || !intlike(b)) return fail(E_ERR, "operator %d on %s and %s", op, kname(a->k), kname(b->k));
    mpz_srcptr x = zof(a, 0), y = zof(b, 1);
    Big *r = big_for(d);
    switch (op) {
    case ADD: mpz_add(r->z, x, y); break;
    case SUB: mpz_sub(r->z, x, y); break;
    case MUL:
        if (issmall(b) && smallv(b) >= 0) mpz_mul_ui(r->z, x, (unsigned long)smallv(b));
        else if (issmall(a) && smallv(a) >= 0) mpz_mul_ui(r->z, y, (unsigned long)smallv(a));
        else mpz_mul(r->z, x, y);
        break;
    case FDIV: if (!mpz_sgn(y)) goto zde;
        if (issmall(b) && smallv(b) > 0) mpz_fdiv_q_ui(r->z, x, (unsigned long)smallv(b)); else mpz_fdiv_q(r->z, x, y); break;
    case FMOD: if (!mpz_sgn(y)) goto zde;
        if (issmall(b) && smallv(b) > 0) mpz_set_ui(r->z, mpz_fdiv_ui(x, (unsigned long)smallv(b))); else mpz_fdiv_r(r->z, x, y); break;
    case SHL: if (mpz_sgn(y) < 0 || !mpz_fits_ulong_p(y)) goto bad; mpz_mul_2exp(r->z, x, mpz_get_ui(y)); break;
    case SHR: if (mpz_sgn(y) < 0) goto bad;
        if (!mpz_fits_ulong_p(y)) mpz_set_si(r->z, mpz_sgn(x) < 0 ? -1 : 0); else mpz_fdiv_q_2exp(r->z, x, mpz_get_ui(y)); break;
    case AND: mpz_and(r->z, x, y); break;
    case OR: mpz_ior(r->z, x, y); break;
    case XOR: mpz_xor(r->z, x, y); break;
    case POW: if (mpz_sgn(y) < 0 || !mpz_fits_ulong_p(y)) goto bad; mpz_pow_ui(r->z, x, mpz_get_ui(y)); break;
    default: goto bad;
    }
    big_put(d, r); return E_OK;
zde:
    if (r != d->b) big_drop(r);
    return fail(E_ERR, "ZeroDivisionError");
bad:
    if (r != d->b) big_drop(r);
    return fail(E_ERR, "bad operands for operator %d", op);
}
static Res cmpop(int op, Val *d, Val *a, Val *b) {
    int r;
    if (op == EQ || op == NE) { r = v_eq(a, b); v_bool(d, op == EQ ? r : !r); return E_OK; }
    if (op == IS || op == ISNOT) {
        if (a->k == K_NONE || b->k == K_NONE) r = a->k == b->k;
        else if (a->k == K_BOOL && b->k == K_BOOL) r = a->t == b->t;
        else if (a->k == K_STR && b->k == K_STR) r = a->t == b->t;
        else return fail(E_ERR, "'is' between %s and %s", kname(a->k), kname(b->k));
        v_bool(d, op == IS ? r : !r); return E_OK;
    }
    int c;
    if (intlike(a) && intlike(b)) c = icmp(a, b);
    else if ((a->k == K_FLT || intlike(a)) && (b->k == K_FLT || intlike(b))) { double x = dof(a), y = dof(b); c = (x > y) - (x < y); }
    else return fail(E_ERR, "ordering %s and %s", kname(a->k), kname(b->k));
    switch (op) { case LT: r = c < 0; break; case LE: r = c <= 0; break; case GT: r = c > 0; break; default: r = c >= 0; }
    v_bool(d, r); return E_OK;
}

typedef struct Frame { Val *r; struct Frame *next; } Frame;
static Frame **ffree;
static Frame *frame_get(int fi) {
    Frame *f = ffree[fi];
    if (f) { ffree[fi] = f->next; return f; }
    f = xmalloc(sizeof(Frame)); f->r = xmalloc(sizeof(Val) * (funcs[fi].nregs + 1));
    for (int i = 0; i < funcs[fi].nregs; i++) v_init(&f->r[i]);
    return f;
}

static Res exec(Func *fn, Val *r, Val *ret) {
    long *c = fn->code; long pc = 0; Res e;
#define O(x) ((x) >= 0 ? &r[(x)] : &consts[-1 - (x)])
    for (;;) {
        long *I = c + pc; int op = (int)I[0];
        switch (op) {
        case CONST: v_set(&r[I[1]], &consts[I[2]]); pc += 3; break;
        case MOV: v_set(&r[I[1]], O(I[2])); pc += 3; break;
        case ADD: case SUB: case MUL: case FDIV: case FMOD: case SHL: case SHR: case AND: case OR: case XOR: case POW:
            if ((e = binop(op, &r[I[1]], O(I[2]), O(I[3])))) return e; pc += 4; break;
        case MIN: case MAX: {
            Val *d = &r[I[1]], *a = O(I[2]), *b = O(I[3]); int take_b;
            if (intlike(a) && intlike(b)) { int cc = icmp(b, a); take_b = op == MIN ? cc < 0 : cc > 0; }
            else { Val t; v_init(&t); if ((e = cmpop(op == MIN ? LT : GT, &t, b, a))) return e; take_b = t.t; }
            v_set(d, take_b ? b : a); /* Python keeps the first of equal values */
            pc += 4; break; }
        case NEG: { Val *d = &r[I[1]], *a = O(I[2]);
            if (a->k == K_FLT) v_flt(d, -a->f);
            else if (!intlike(a)) return fail(E_ERR, "neg of %s", kname(a->k));
            else if (issmall(a) && smallv(a) != LONG_MIN) v_small(d, -smallv(a));
            else { mpz_srcptr x = zof(a, 0); Big *bb = big_for(d); mpz_neg(bb->z, x); big_put(d, bb); }
            pc += 3; break; }
        case ABS: { Val *d = &r[I[1]], *a = O(I[2]);
            if (!intlike(a)) return fail(E_ERR, "abs of %s", kname(a->k));
            if (issmall(a) && smallv(a) != LONG_MIN) v_small(d, labs(smallv(a)));
            else { mpz_srcptr x = zof(a, 0); Big *bb = big_for(d); mpz_abs(bb->z, x); big_put(d, bb); }
            pc += 3; break; }
        case NOT: v_bool(&r[I[1]], !truth(O(I[2]))); pc += 3; break;
        case BOOL: v_bool(&r[I[1]], truth(O(I[2]))); pc += 3; break;
        case BL: { Val *d = &r[I[1]], *a = O(I[2]); long bits;
            if (!intlike(a)) return fail(E_ERR, "bit_length of %s", kname(a->k));
            if (issmall(a)) { long x = smallv(a); unsigned long ux = x < 0 ? 0UL - (unsigned long)x : (unsigned long)x; bits = ux ? 64 - __builtin_clzl(ux) : 0; }
            else bits = (long)mpz_sizeinbase(a->b->z, 2);
            v_small(d, bits); pc += 3; break; }
        case INT: { Val *d = &r[I[1]], *a = O(I[2]);
            if (a->k == K_FLT) { mpz_set_d(tmpz[2], a->f); v_mpz(d, tmpz[2]); }
            else if (a->k == K_BOOL) v_small(d, a->t);
            else if (a->k == K_INT) v_set(d, a);
            else return fail(E_ERR, "int of %s", kname(a->k));
            pc += 3; break; }
        case LEN: { Val *d = &r[I[1]], *a = O(I[2]);
            if (a->k == K_TUP) v_small(d, tlen(a)); else if (a->k == K_STR) v_small(d, (long)strlen(strs[a->t]));
            else return fail(E_ERR, "len of %s", kname(a->k));
            pc += 3; break; }
        case EQ: case NE: case LT: case LE: case GT: case GE: case IS: case ISNOT:
            if ((e = cmpop(op, &r[I[1]], O(I[2]), O(I[3])))) return e; pc += 4; break;
        case JMP: pc = I[1]; break;
        case JF: pc = truth(O(I[1])) ? pc + 3 : I[2]; break;
        case JT: pc = truth(O(I[1])) ? I[2] : pc + 3; break;
        case TUP: { int n = (int)I[2]; Tup *u = tup_new(n);
            for (int i = 0; i < n; i++) v_set(&u->it[i], O(I[3 + i]));
            v_tup(&r[I[1]], u); pc += 3 + n; break; }
        case IDX: { Val *d = &r[I[1]], *a = O(I[2]), *k = O(I[3]);
            if (a->k != K_TUP) return fail(E_ERR, "index into %s", kname(a->k));
            if (!issmall(k)) return fail(E_ERR, "bad index");
            long i = smallv(k); if (i < 0) i += tlen(a); if (i < 0 || i >= tlen(a)) return fail(E_ERR, "IndexError");
            v_set(d, titem(a, (int)i)); pc += 4; break; }
        case IDXD: { Val *d = &r[I[1]], *a = O(I[2]); Dict *D = &dicts[I[3]]; int found = -1;
            for (int i = 0; i < D->n; i++) if (v_eq(a, &consts[D->k[i]])) { found = D->v[i]; break; }
            if (found < 0) return fail(E_ERR, "KeyError");
            v_set(d, &consts[found]); pc += 4; break; }
        case SLICE: { Val *d = &r[I[1]], *a = O(I[2]); long lo = I[3] - (1L << 31), hi = I[4] - (1L << 31);
            if (a->k != K_TUP) return fail(E_ERR, "slice of %s", kname(a->k));
            long n = tlen(a); if (lo < 0) lo += n; if (hi < 0) hi += n; if (lo < 0) lo = 0; if (hi > n) hi = n; if (lo > n) lo = n; if (hi < lo) hi = lo;
            Tup *u = tup_new((int)(hi - lo)); for (long i = lo; i < hi; i++) v_set(&u->it[i - lo], titem(a, (int)i));
            v_tup(d, u); pc += 5; break; }
        case UNPACK: { Val *a = O(I[1]); int n = (int)I[2];
            if (a->k != K_TUP) return fail(E_ERR, "cannot unpack %s", kname(a->k));
            if (tlen(a) != n) return fail(E_ERR, "ValueError: expected %d values, got %d", n, tlen(a));
            Tup *u = a->u; u->rc++; /* a may be overwritten by one of the targets */
            for (int i = 0; i < n; i++) v_set(&r[I[3 + i]], &u->it[i]);
            tup_drop(u); pc += 3 + n; break; }
        case CALL: { int fi = (int)I[1]; int n = (int)I[3]; Val *args[64]; if (n > 64) return fail(E_ERR, "too many args");
            for (int i = 0; i < n; i++) args[i] = O(I[4 + i]);
            if ((e = call(fi, &r[I[2]], args, n))) return e; pc += 4 + n; break; }
        case RET: v_set(ret, O(I[1])); return E_OK;
        case STUCK: return fail(E_STUCK, "%s", strs[consts[I[1]].t]);
        case IN: { Val *d = &r[I[1]], *a = O(I[2]), *t = O(I[3]); int found = 0;
            if (t->k != K_TUP) return fail(E_ERR, "'in' needs a tuple");
            for (int i = 0; i < tlen(t); i++) if (v_eq(a, titem(t, i))) { found = 1; break; }
            v_bool(d, found); pc += 4; break; }
        case IND: { Val *d = &r[I[1]], *a = O(I[2]); Dict *D = &dicts[I[3]]; int found = 0;
            for (int i = 0; i < D->n; i++) if (v_eq(a, &consts[D->k[i]])) { found = 1; break; }
            v_bool(d, found); pc += 4; break; }
        case CJF: case CJT: { Val *a = O(I[2]), *b = O(I[3]); int c, cop = (int)I[1];
            if (issmall(a) && issmall(b) && cop >= EQ && cop <= GE) {
                long x = smallv(a), y = smallv(b);
                switch (cop) { case EQ: c = x == y; break; case NE: c = x != y; break; case LT: c = x < y; break;
                    case LE: c = x <= y; break; case GT: c = x > y; break; default: c = x >= y; }
            } else { Val t; v_init(&t); if ((e = cmpop(cop, &t, a, b))) return e; c = t.t; }
            pc = (c == (op == CJT)) ? I[4] : pc + 5; break; }
        case FMT: { int n = (int)I[3]; if ((e = fmt_op(&r[I[1]], strs[consts[I[2]].t], r, I + 4, n))) return e; pc += 4 + n; break; }
        case CYCLE: { Val t; v_init(&t); if ((e = cycle_accel(&t, (int)I[2], O(I[3])))) { v_clear(&t); return e; }
            v_set(&r[I[1]], &t); v_clear(&t); pc += 4; break; }
        default: return fail(E_ERR, "bad opcode %d", op);
        }
    }
}
static Res call(int fi, Val *ret, Val **args, int nargs) {
    Func *fn = &funcs[fi];
    if (nargs != fn->nargs) return fail(E_ERR, "%s takes %d arguments", fn->name, fn->nargs);
    if (++depth > 10000) return fail(E_ERR, "recursion too deep");
    Frame *f = frame_get(fi);
    for (int i = 0; i < nargs; i++) v_set(&f->r[i], args[i]);
    Res e = exec(fn, f->r, ret);
    f->next = ffree[fi]; ffree[fi] = f; depth--;
    return e;
}

/* ------------------------------------------------------------------ minimal JSON (engine.py checkpoints) */
typedef struct J { int k; /* 0 null 1 bool 2 num 3 str 4 arr 5 obj */ int b; char *s; int n; struct J *a; char **keys; } J;
static const char *jp;
static void jws(void) { while (*jp == ' ' || *jp == '\n' || *jp == '\t' || *jp == '\r') jp++; }
static char *jstr(void) {
    if (*jp != '"') die("json: string expected");
    jp++; Buf b = {0}; bputs(&b, "");
    while (*jp && *jp != '"') {
        if (*jp == '\\') { jp++; char c = *jp; if (c == 'n') c = '\n'; else if (c == 't') c = '\t';
            else if (c == 'u') { unsigned x; sscanf(jp + 1, "%4x", &x); jp += 4; c = (char)(x < 128 ? x : '?'); }
            bput(&b, &c, 1); jp++; }
        else bput(&b, jp++, 1);
    }
    if (*jp != '"') die("json: unterminated string"); jp++;
    return b.s;
}
static void jparse(J *v) {
    jws(); v->n = 0; v->a = NULL; v->keys = NULL; v->s = NULL;
    if (*jp == '{' || *jp == '[') {
        int obj = *jp == '{'; jp++; v->k = obj ? 5 : 4; int cap = 0;
        jws(); if (*jp == (obj ? '}' : ']')) { jp++; return; }
        for (;;) {
            if (v->n == cap) { cap = cap ? cap * 2 : 8; v->a = xrealloc(v->a, sizeof(J) * cap); if (obj) v->keys = xrealloc(v->keys, sizeof(char *) * cap); }
            if (obj) { jws(); v->keys[v->n] = jstr(); jws(); if (*jp != ':') die("json: ':' expected"); jp++; }
            jparse(&v->a[v->n++]); jws();
            if (*jp == ',') { jp++; continue; }
            if (*jp == (obj ? '}' : ']')) { jp++; return; }
            die("json: bad container");
        }
    }
    if (*jp == '"') { v->k = 3; v->s = jstr(); return; }
    if (!strncmp(jp, "null", 4)) { v->k = 0; jp += 4; return; }
    if (!strncmp(jp, "true", 4)) { v->k = 1; v->b = 1; jp += 4; return; }
    if (!strncmp(jp, "false", 5)) { v->k = 1; v->b = 0; jp += 5; return; }
    const char *q = jp; while (*q && strchr("+-0123456789.eE", *q)) q++;
    if (q == jp) die("json: unexpected character '%c'", *jp);
    v->k = 2; v->s = strndup(jp, q - jp); jp = q;
}
static J *jget(J *o, const char *k) { if (o->k != 5) return NULL; for (int i = 0; i < o->n; i++) if (!strcmp(o->keys[i], k)) return &o->a[i]; return NULL; }
static void jesc(FILE *f, const char *s) {
    fputc('"', f);
    for (; *s; s++) { unsigned char c = (unsigned char)*s; if (c == '"' || c == '\\') { fputc('\\', f); fputc(c, f); } else if (c < 32) fprintf(f, "\\u%04x", c); else fputc(c, f); }
    fputc('"', f);
}

/* ------------------------------------------------------------------ run state */

/* ------------------------------------------------------------------ run state */
static Val S;                 /* the current state */
static mpz_t N;               /* map steps so far (engine.py n) */
static mpz_t *lab_cnt; static int lab_cap; static int *lab_used; static int *lab_order; static int nlab;
static int has_closest; static long closest; static mpz_t closest_at;
static double base_sec; static char result[4200] = "running"; static long long iters;
static volatile sig_atomic_t got_term;
static void on_term(int s) { (void)s; got_term = 1; }
static double now(void) { struct timeval tv; gettimeofday(&tv, 0); return tv.tv_sec + tv.tv_usec * 1e-6; }

static void lab_add(int id, mpz_srcptr k) {
    if (id >= lab_cap) {
        int nc = id * 2 + 64; lab_cnt = xrealloc(lab_cnt, sizeof(mpz_t) * nc); lab_used = xrealloc(lab_used, sizeof(int) * nc);
        lab_order = xrealloc(lab_order, sizeof(int) * nc);
        for (int i = lab_cap; i < nc; i++) { mpz_init(lab_cnt[i]); lab_used[i] = 0; } lab_cap = nc;
    }
    if (!lab_used[id]) { lab_used[id] = 1; lab_order[nlab++] = id; }
    mpz_add(lab_cnt[id], lab_cnt[id], k);
}
static long val_bits(const Val *v) {
    if (v->k != K_INT) return 0;
    if (v->b) return (long)mpz_sizeinbase(v->b->z, 2);
    unsigned long ux = v->s < 0 ? 0UL - (unsigned long)v->s : (unsigned long)v->s; return ux ? 64 - __builtin_clzl(ux) : 0;
}
static long state_bits(const Val *s) {
    long b = 0;
    if (s->k != K_TUP) return 0;
    for (int i = 0; i < tlen(s); i++) { long x = val_bits(titem(s, i)); if (x > b) b = x; }
    return b;
}
static void fput_int(FILE *f, const Val *v, int base) {
    if (v->b) { mpz_out_str(f, base, v->b->z); return; }
    unsigned long ux = v->s < 0 ? 0UL - (unsigned long)v->s : (unsigned long)v->s;
    fprintf(f, base == 16 ? "%s%lx" : "%s%lu", v->s < 0 ? "-" : "", ux);
}

static void save_ckpt(const char *path, double t0) {
    if (!path) return;
    char tmp[4200]; snprintf(tmp, sizeof tmp, "%s.tmp", path);
    FILE *f = fopen(tmp, "w"); if (!f) die("cannot write %s", tmp);
    fprintf(f, "{\"slug\": "); jesc(f, slug); fprintf(f, ", \"machine\": "); jesc(f, machine);
    fprintf(f, ", \"n\": "); mpz_out_str(f, 10, N);
    fprintf(f, ", \"state\": [");
    for (int i = 0; i < tlen(&S); i++) {
        const Val *v = titem(&S, i); if (i) fprintf(f, ", ");
        if (v->k == K_INT) { fprintf(f, "[\"i\", \""); fput_int(f, v, 16); fprintf(f, "\"]"); }
        else if (v->k == K_STR) { fprintf(f, "[\"t\", "); jesc(f, strs[v->t]); fprintf(f, "]"); }
        else if (v->k == K_BOOL) fprintf(f, "[\"t\", %s]", v->t ? "true" : "false");
        else if (v->k == K_NONE) fprintf(f, "[\"t\", null]");
        else die("state component of kind %s cannot be saved", kname(v->k));
    }
    fprintf(f, "], \"labels\": {");
    for (int i = 0; i < nlab; i++) { int id = lab_order[i]; if (i) fprintf(f, ", "); jesc(f, strs[id]); fprintf(f, ": "); mpz_out_str(f, 10, lab_cnt[id]); }
    fprintf(f, "}, \"closest\": ");
    if (has_closest) { fprintf(f, "%ld, \"closest_at\": ", closest); mpz_out_str(f, 10, closest_at); } else fprintf(f, "null, \"closest_at\": null");
    fprintf(f, ", \"result\": "); jesc(f, result);
    fprintf(f, ", \"seconds\": %.6f, \"max_bits\": %ld, \"engine\": \"gmpmap\"}", base_sec + now() - t0, state_bits(&S));
    if (fflush(f) || fsync(fileno(f)) || fclose(f)) die("write failed: %s", tmp);
    if (rename(tmp, path)) die("rename %s failed", tmp);
}
static int load_ckpt(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) return 0;
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = xmalloc(sz + 1); if ((long)fread(buf, 1, sz, f) != sz) die("read %s", path); buf[sz] = 0; fclose(f);
    J root; jp = buf; jparse(&root);
    J *sl = jget(&root, "slug"); if (!sl || sl->k != 3 || strcmp(sl->s, slug)) die("%s is a checkpoint of another map", path);
    J *n = jget(&root, "n"); if (!n || n->k != 2 || mpz_set_str(N, n->s, 10)) die("checkpoint n");
    J *st = jget(&root, "state"); if (!st || st->k != 4) die("checkpoint state");
    Tup *u = tup_new(st->n);
    for (int i = 0; i < st->n; i++) {
        J *c = &st->a[i]; if (c->k != 4 || c->n != 2 || c->a[0].k != 3) die("checkpoint state component");
        Val *v = &u->it[i]; J *x = &c->a[1];
        if (!strcmp(c->a[0].s, "i")) { if (x->k != 3) die("int component"); set_hex(v, x->s); }
        else if (x->k == 3) v_str(v, intern(x->s));
        else if (x->k == 1) v_bool(v, x->b);
        else if (x->k == 0) v_none(v);
        else die("checkpoint tag component");
    }
    v_tup(&S, u);
    J *lb = jget(&root, "labels");
    if (lb && lb->k == 5) for (int i = 0; i < lb->n; i++) { mpz_t t; mpz_init(t); if (lb->a[i].k != 2 || mpz_set_str(t, lb->a[i].s, 10)) die("label count"); lab_add(intern(lb->keys[i]), t); mpz_clear(t); }
    J *cl = jget(&root, "closest"), *ca2 = jget(&root, "closest_at");
    if (cl && cl->k == 2) { has_closest = 1; closest = atol(cl->s); if (ca2 && ca2->k == 2) mpz_set_str(closest_at, ca2->s, 10); }
    J *rs = jget(&root, "result"); if (rs && rs->k == 3) snprintf(result, sizeof result, "%s", rs->s);
    J *se = jget(&root, "seconds"); if (se && se->k == 2) base_sec = atof(se->s);
    free(buf); /* the parsed tree is leaked on purpose (loaded once) */
    return 1;
}

/* one engine iteration: E_OK with *halted, or E_STUCK / E_ERR; out = new state, k = steps, lab = label id */
static Val ret_v;
static Res iterate(int use_accel, Val *out, mpz_t k, int *lab, int *halted) {
    Val *args[1] = {&S};
    Res e;
    if (use_accel && f_accel >= 0) {
        if ((e = call(f_accel, &ret_v, args, 1))) return e;
        if (ret_v.k != K_TUP || tlen(&ret_v) != 3) return fail(E_ERR, "accel must return (state, k, label)");
        Val *kv = titem(&ret_v, 1);
        if (!intlike(kv)) return fail(E_ERR, "accel k not an int");
        mpz_set(k, zof(kv, 0));
    } else {
        if ((e = call(f_step, &ret_v, args, 1))) return e;
        if (ret_v.k != K_TUP || tlen(&ret_v) != 2) return fail(E_ERR, "step must return (state, label)");
        mpz_set_ui(k, 1);
    }
    Val *lv = titem(&ret_v, tlen(&ret_v) - 1);
    if (lv->k != K_STR) return fail(E_ERR, "label not a str");
    *lab = lv->t;
    Val *sv = titem(&ret_v, 0);
    *halted = sv->k == K_NONE;
    if (!*halted) { if (sv->k != K_TUP) return fail(E_ERR, "new state is not a tuple"); v_set(out, sv); }
    v_clear(&ret_v);
    return E_OK;
}
static Res margin_of(int *has, long *m) {
    *has = 0;
    if (f_margin < 0) return E_OK;
    Val *args[1] = {&S}; Res e;
    if ((e = call(f_margin, &ret_v, args, 1))) return e;
    if (ret_v.k == K_NONE) return E_OK;
    if (!intlike(&ret_v) || !issmall(&ret_v)) return fail(E_ERR, "margin is not a machine-size int");
    *has = 1; *m = smallv(&ret_v); return E_OK;
}

static void write_progress(const char *dir, double t0) {
    if (!dir) return;
    char p[4200], tmp[4300]; snprintf(p, sizeof p, "%s/PROGRESS", dir); snprintf(tmp, sizeof tmp, "%s/PROGRESS.tmp", dir);
    FILE *f = fopen(tmp, "w"); if (!f) return;
    size_t nd = mpz_sizeinbase(N, 10);
    if (nd <= 15) { fprintf(f, "%s n=", slug); mpz_out_str(f, 10, N); }
    else fprintf(f, "%s n~1e%zu", slug, nd - 1);
    fprintf(f, " bits=%ld closest=", state_bits(&S));
    if (has_closest) fprintf(f, "%ld", closest); else fprintf(f, "None");
    fprintf(f, " %s %.0fs\n", result, base_sec + now() - t0);
    fclose(f); rename(tmp, p);
}
static void print_n(FILE *f, mpz_srcptr n) {
    size_t nd = mpz_sizeinbase(n, 10);
    if (nd <= 15) mpz_out_str(f, 10, n); else fprintf(f, "~1e%zu", nd - 1);
}
static void report(const char *what) {
    printf("%s: %s n=", slug, what); print_n(stdout, N); printf(" bits=%ld closest=", state_bits(&S));
    if (has_closest) { printf("%ld@", closest); print_n(stdout, closest_at); } else printf("None@None");
    printf(" iterations=%lld", iters);
}

static int cmd_run(int argc, char **argv) {
    const char *ck = NULL; double seconds = -1, every = -1; long bits_target = -1; mpz_t steps; int has_steps = 0; mpz_init(steps);
    for (int i = 0; i < argc; i++) {
        if (!strcmp(argv[i], "--ckpt") && i + 1 < argc) ck = argv[++i];
        else if (!strcmp(argv[i], "--steps") && i + 1 < argc) { has_steps = 1; i++;
            if (strpbrk(argv[i], "e.E")) mpz_set_d(steps, atof(argv[i])); else if (mpz_set_str(steps, argv[i], 10)) die("bad --steps"); }
        else if (!strcmp(argv[i], "--seconds") && i + 1 < argc) seconds = atof(argv[++i]);
        else if (!strcmp(argv[i], "--every") && i + 1 < argc) every = atof(argv[++i]);
        else if (!strcmp(argv[i], "--bits") && i + 1 < argc) bits_target = atol(argv[++i]);
        else die("run: unknown option %s", argv[i]);
    }
    const char *lrdir = getenv("LR_CKPT"); char ckbuf[4200];
    if (!ck && lrdir) { snprintf(ckbuf, sizeof ckbuf, "%s/%s.json", lrdir, slug); ck = ckbuf; }
    if (every < 0) every = lrdir ? 120 : 60;
    if (!ck || !load_ckpt(ck)) { v_set(&S, &consts[start_c]); mpz_set_ui(N, 0); }
    signal(SIGTERM, on_term); signal(SIGINT, on_term);
    double t0 = now(), tlast = t0;
    if (strcmp(result, "running")) { printf("%s: already finished: %s\n", slug, result); return 0; }
    if (seconds >= 0 && base_sec >= seconds) { printf("%s: seconds budget already spent\n", slug); return 0; }
    if (has_steps && mpz_cmp(N, steps) >= 0) { printf("%s: step target already reached\n", slug); return 0; }
    mpz_t k; mpz_init(k);
    Val s2; v_init(&s2);
    int chk = 0, finished = 0;
    for (;;) {
        int lab, halted; Res e = iterate(1, &s2, k, &lab, &halted);
        if (e == E_STUCK) { snprintf(result, sizeof result, "stuck: %s", errmsg); finished = 1; break; }
        if (e == E_ERR) { fprintf(stderr, "%s: error at n=", slug); mpz_out_str(stderr, 10, N); fprintf(stderr, ": %s (checkpoint not updated)\n", errmsg); return 2; }
        mpz_add(N, N, k); lab_add(lab, k); iters++;
        if (halted) { snprintf(result, sizeof result, "HALT"); finished = 1; break; }
        v_set(&S, &s2); v_clear(&s2);
        if (f_margin >= 0 && mpz_cmp_ui(N, 1000) > 0) {
            int has; long m;
            if ((e = margin_of(&has, &m))) {
                if (e == E_STUCK) { snprintf(result, sizeof result, "stuck: %s", errmsg); finished = 1; break; }
                fprintf(stderr, "%s: margin error: %s\n", slug, errmsg); return 2;
            }
            if (has) {
                long g = state_bits(&S) - m;
                if (!has_closest || g > closest) { has_closest = 1; closest = g; mpz_set(closest_at, N); }
            }
        }
        if (has_steps && mpz_cmp(N, steps) >= 0) { finished = 1; break; }
        if (++chk >= 64) {
            chk = 0; double t = now();
            if (seconds >= 0 && base_sec + t - t0 >= seconds) { finished = 1; break; }
            if (bits_target >= 0 && state_bits(&S) >= bits_target) { finished = 1; break; }
            if (got_term) break;
            if (t - tlast >= every) {
                tlast = t; save_ckpt(ck, t0); write_progress(lrdir, t0);
                report("running"); printf(" %.0fs\n", base_sec + t - t0); fflush(stdout);
            }
        }
    }
    save_ckpt(ck, t0); write_progress(lrdir, t0);
    report(result); printf(" %.0fs\n", base_sec + now() - t0); fflush(stdout);
    if (got_term && !finished) return 3;
    return 0;
}

static int cmd_orbit(int argc, char **argv) {
    if (argc < 1) die("orbit N");
    long cnt = atol(argv[0]); int plain = 0; const char *ck = NULL;
    for (int i = 1; i < argc; i++) { if (!strcmp(argv[i], "--plain")) plain = 1; else if (!strcmp(argv[i], "--ckpt") && i + 1 < argc) ck = argv[++i]; else die("orbit: unknown option"); }
    if (!ck || !load_ckpt(ck)) { v_set(&S, &consts[start_c]); mpz_set_ui(N, 0); }
    mpz_t k; mpz_init(k); Buf b = {0}; Val s2; v_init(&s2);
    for (long i = 0; i < cnt; i++) {
        int lab, halted; Res e = iterate(!plain, &s2, k, &lab, &halted);
        depth = 0;
        b.n = 0; bputs(&b, ""); canon(&b, &S);
        char *ns = mpz_get_str(NULL, 16, N);
        if (e == E_STUCK) { printf("%s %s STUCK\n", ns, b.s); free(ns); break; }
        if (e == E_ERR) { printf("%s %s ERROR %s\n", ns, b.s, errmsg); free(ns); break; }
        char *ks = mpz_get_str(NULL, 16, k);
        printf("%s %s '%s' %s\n", ns, b.s, strs[lab], ks); free(ns); free(ks);
        mpz_add(N, N, k);
        if (halted) { printf("HALT\n"); break; }
        v_set(&S, &s2); v_clear(&s2);
    }
    return 0;
}

static int cmd_eval(int argc, char **argv) {
    if (argc < 1) die("eval FUNC");
    int fi = !strcmp(argv[0], "step") ? f_step : !strcmp(argv[0], "accel") ? f_accel : !strcmp(argv[0], "margin") ? f_margin : -2;
    if (fi == -2) die("eval: FUNC is step, accel or margin");
    if (fi < 0) die("eval: the module has no %s", argv[0]);
    char *line = NULL; size_t cap = 0; Buf b = {0}; Val in; v_init(&in);
    while (getline(&line, &cap, stdin) >= 0) {
        line[strcspn(line, "\n")] = 0;
        if (!parse_canon(line, &in)) { printf("BADINPUT\n"); continue; }
        Val *args[1] = {&in};
        Res e = call(fi, &ret_v, args, 1);
        depth = 0;
        if (e == E_STUCK) { printf("STUCK\n"); continue; }
        if (e == E_ERR) { printf("ERROR %s\n", errmsg); continue; }
        b.n = 0; bputs(&b, ""); canon(&b, &ret_v); printf("%s\n", b.s);
    }
    fflush(stdout);
    return 0;
}

/* check [FILE]: the checkpoint (default $LR_CKPT/<slug>.json) parses, belongs to this map, and its state can be
   stepped (a halt or Stuck is fine, a type error is not).  For longrun's --verify. */
static int cmd_check(int argc, char **argv) {
    const char *ck = argc > 0 ? argv[0] : NULL; char ckbuf[4200];
    const char *lrdir = getenv("LR_CKPT");
    if (!ck && lrdir) { snprintf(ckbuf, sizeof ckbuf, "%s/%s.json", lrdir, slug); ck = ckbuf; }
    if (!ck) die("check: no checkpoint named and LR_CKPT not set");
    if (!load_ckpt(ck)) { fprintf(stderr, "check: no checkpoint %s\n", ck); return 1; }
    if (S.k != K_TUP) { fprintf(stderr, "check: state is not a tuple\n"); return 1; }
    mpz_t k; mpz_init(k); Val s2; v_init(&s2); int lab, halted;
    Res e = iterate(0, &s2, k, &lab, &halted);
    if (e == E_ERR) { fprintf(stderr, "check: step fails on the checkpoint state: %s\n", errmsg); return 1; }
    report(result); printf(" ok\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: gmpmap PROG.gmb run|orbit|eval|info ...\n"); return 2; }
    for (int i = 0; i < 4; i++) mpz_init(tmpz[i]);
    mpz_init(hexz); mpz_init(N); mpz_init(closest_at); v_init(&S); v_init(&ret_v); cycle_init();
    intern(""); load(argv[1]);
    ffree = xmalloc(sizeof(Frame *) * (nfuncs + 1)); for (int i = 0; i < nfuncs; i++) ffree[i] = NULL;
    if (!strcmp(argv[2], "run")) return cmd_run(argc - 3, argv + 3);
    if (!strcmp(argv[2], "orbit")) return cmd_orbit(argc - 3, argv + 3);
    if (!strcmp(argv[2], "eval")) return cmd_eval(argc - 3, argv + 3);
    if (!strcmp(argv[2], "check")) return cmd_check(argc - 3, argv + 3);
    if (!strcmp(argv[2], "info")) {
        printf("%s %s vars", slug, machine); for (int i = 0; i < nvars; i++) printf(" %s", varnames[i]);
        printf(" step=%d accel=%d margin=%d funcs=%d consts=%d\n", f_step, f_accel, f_margin, nfuncs, nconsts); return 0;
    }
    die("unknown command %s", argv[2]);
    return 2;
}
