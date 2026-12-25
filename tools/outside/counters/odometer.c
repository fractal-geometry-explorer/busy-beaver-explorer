/* odometer: the same map as odometer.py, for long runs. gcc -O2 -o odometer odometer.c
   usage: odometer SECONDS K < rules     (run.py writes the rules)
   A line "R 1010 R 0 -": in mode R, reading 1010, go to mode R, push token 0, write nothing ("-" for none, "." for no
   token, "43" for two with 3 on top, new mode H for a halt). "X 3 L . 0010": token 3 met from the right. "S 020 0101": the stack (top last) and the
   word (next cell first) at the start.
   Prints: rules used, decimal digits of the largest number of visits one subtraction stands for, tokens, word cells. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
enum { MAXT = 1 << 26, LIMBS = 4096 };
static unsigned char *st, *w;               /* stack, top last; word, next cell last */
static long nst, nw;
static struct rule { int len, set, mode; char tok[8], out[12]; } R[6][5000], X[10];
static int K, mode;                         /* modes: 0 R, 1 A, 2 L, 3 halt, 4 F, 5 P */
static u64 big[LIMBS];
static long bestbits = 0, *chi, nch;

static int md(char c) { return strchr("RALHFP", c) - "RALHFP"; }
static int key(const char *s) { int k = 1; while (*s) k = 2 * k + *s++ - '0'; return k; }
static void out(const char *s) { for (int i = strlen(s) - 1; i >= 0; i--) if (s[i] != '-') w[nw++] = s[i] - '0'; }

/* 1: done, 0: nothing to give, -1: another token is in the way */
static int subtract(void) {
    u128 n = 1;
    int nl = 0, res = 1;                    /* nl limbs in big when n does not fit */
    long i = nst - 1;
    nch = 0;
    for (;; i--) {
        if (!nl && !n) break;
        if (i < 0) { res = 0; break; }
        int t = st[i];
        if (t > 2) { res = -1; break; }
        if (!nl && (n >> 120)) { big[0] = (u64)n; big[1] = (u64)(n >> 64); nl = 2; }
        if (t == 2) {
            if (!nl) n *= K;
            else {
                u64 c = 0;
                for (int j = 0; j < nl; j++) { u128 x = (u128)big[j] * K + c; big[j] = (u64)x; c = (u64)(x >> 64); }
                if (c) { if (nl == LIMBS) { puts("too large"); exit(1); } big[nl++] = c; }
            }
        } else {
            int b = 1 - t;
            if (!nl) { st[i] = 1 - ((b - (int)(n & 1)) & 1); n = (n - b + 1) >> 1; }
            else {
                st[i] = 1 - ((b - (int)(big[0] & 1)) & 1);
                if (!b) for (int j = 0; j < nl && !++big[j]; j++);      /* n + 1 - b; no overflow out of the top in practice */
                for (int j = 0; j < nl; j++) big[j] = big[j] >> 1 | (j + 1 < nl ? big[j + 1] << 63 : 0);
                while (nl && !big[nl - 1]) nl--;
                if (nl < 2) { n = nl ? big[0] : 0; nl = 0; }
            }
            if (st[i] != t) chi[nch++] = i;
        }
        long bits = nl ? 64L * nl - __builtin_clzll(big[nl - 1])
                       : (n >> 64) ? 128 - __builtin_clzll((u64)(n >> 64)) : n ? 64 - __builtin_clzll((u64)n) : 0;
        if (bits > bestbits) bestbits = bits;
    }
    if (res <= 0) while (nch) { long j = chi[--nch]; st[j] ^= 1; }
    return res;
}

static void drain(void) {                   /* deepest token nearest to the head */
    static const char *r3[] = {"010", "110", "100"}, *r2[] = {"000", "100"};
    int nl = 0;                             /* what the tokens so far have to give, in big */
    unsigned char *kind = malloc(nst + 1);
    for (long i = 0; i < nst; i++) {
        u64 c = 0;
        if (st[i] == 2) {
            for (int j = nl - 1; j >= 0; j--) { u128 x = (u128)c << 64 | big[j]; big[j] = (u64)(x / K); c = (u64)(x % K); }
            kind[i] = c;
        } else {
            c = 1 - st[i];
            for (int j = 0; j < nl; j++) { u64 x = big[j]; big[j] = x << 1 | c; c = x >> 63; }
            if (c) { if (nl == LIMBS) { puts("too large"); exit(1); } big[nl++] = c; }
        }
        while (nl && !big[nl - 1]) nl--;
    }
    for (long i = nst - 1; i >= 0; i--) out(st[i] == 2 ? (K == 3 ? r3 : r2)[kind[i]] : "1010");
    out("10");
    free(kind);
    nst = 0;
}

int main(int argc, char **argv) {
    char a[16], b[64], c[8], d[8], e[64], ln[400];
    double lim = atof(argv[1]);
    K = atoi(argv[2]);
    st = malloc(MAXT); w = malloc(MAXT); chi = malloc(MAXT);
    memset(w, 0, 64);
    nw = 64;                                /* blank cells; more are put in when they run out */
    int maxlen = 0;
    while (fgets(ln, sizeof ln, stdin)) {
        if (ln[0] == 'S') {
            *b = *e = 0;
            sscanf(ln, "S %60s %60s", b, e);
            for (char *p = b; *p; p++) if (*p != '-') st[nst++] = *p - '0';
            out(e);
        } else if (sscanf(ln, "%15s %60s %7s %7s %60s", a, b, c, d, e) == 5) {
            struct rule *r = *a == 'X' ? &X[atoi(b)] : &R[md(*a)][key(b)];
            r->set = 1; r->len = strlen(b); r->mode = md(*c); strcpy(r->tok, *d == '.' ? "" : d);
            strcpy(r->out, e);
            if (*a != 'X' && r->len > maxlen) maxlen = r->len;
        }
    }
    u64 n = 0;
    clock_t t0 = clock();
    for (;; n++) {
        if (!(n & 4095) && (double)(clock() - t0) / CLOCKS_PER_SEC > lim) break;
        if (nst > MAXT - 100 || nw > MAXT - 8 * nst - 100) { puts("no room"); break; }
        struct rule *r = 0;
        if (mode == 2) {
            int s = subtract();
            if (s > 0) { mode = 0; continue; }
            if (!s) { drain(); mode = 0; continue; }
            int t = st[--nst];
            if (t == 0) { st[nst++] = 1; mode = 0; continue; }
            if (t == 1) { out("1010"); continue; }
            if (t == 2) { out(K == 3 ? "010" : "000"); continue; }
            r = &X[t];
        } else {
            if (nw < 16) { memmove(w + 64, w, nw); memset(w, 0, 64); nw += 64; }
            int k = 1, l;
            for (l = 1; l <= maxlen; l++) { k = 2 * k + w[nw - l]; if (R[mode][k].set) { r = &R[mode][k]; break; } }
            if (!r) { printf("no rule after %llu\n", n); return 1; }
            nw -= l;
        }
        if (r->mode == 3) { printf("HALT after %llu\n", n); return 0; }
        for (const char *p = r->tok; *p; p++) st[nst++] = *p - '0';
        out(r->out);
        mode = r->mode;
    }
    printf("RAN %llu %ld %ld %ld\n", n, (long)((bestbits - 1) * 0.30102999566) + 1, nst, nw);
    if (argc > 3) {                         /* the state, to compare with odometer.py */
        printf("%c ", "RALHFP"[mode]);
        for (long i = 0; i < nst; i++) putchar('0' + st[i]);
        putchar(' ');
        while (nw && 1) putchar('0' + w[--nw]);
        putchar('\n');
    }
    return 0;
}
