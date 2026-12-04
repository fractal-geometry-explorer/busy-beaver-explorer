/* dsim: a direct cell-by-cell simulator that prints the configuration hash of cfghash.py at given step counts.
   Written for the cross-check of the deep bounds; shares no code with any accelerator.

   usage: dsim MACHINE TARGETS_FILE      (one target per line, 0x hex or decimal, any order)
   prints "T <target in hex> <hash>" for each target reached, or "HALT <steps>" if the machine halts first.
   The hash: state, then for each side sum of B^i over the cells i (nearest first; the right side starts with the
   head's cell) that hold a 1, modulo P = 2^127 - 1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef unsigned __int128 u128;
static const u128 P = (((u128)1) << 127) - 1;

static u128 addm(u128 a, u128 b) { u128 s = a + b; if (s >= P) s -= P; return s; }

/* a * b mod P for a, b < P */
static u128 mulm(u128 a, u128 b) {
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64), b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    /* 256-bit product as hi:lo */
    u128 mid = p01 + p10;                       /* < 2^127 since a1, b1 < 2^63 */
    u128 lo = p00 + (mid << 64);
    u128 carry = lo < p00;
    u128 hi = p11 + (mid >> 64) + carry;
    /* x = hi * 2^128 + lo = hi * 2 * 2^127 + lo; 2^127 = 1 mod P */
    u128 r = (lo & P) + (lo >> 127);
    r = addm(r % P, ((hi % P) * 2) % P);        /* hi < 2^126, so 2*hi fits */
    return r % P;
}

static u128 parse_u128(const char *s) {
    u128 v = 0;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
        for (s += 2; *s && *s != '\n' && *s != ' '; s++) {
            int c = *s; int d = c >= 'a' ? c - 'a' + 10 : c >= 'A' ? c - 'A' + 10 : c - '0';
            v = v * 16 + d;
        }
    } else for (; *s >= '0' && *s <= '9'; s++) v = v * 10 + (*s - '0');
    return v;
}

static void hex32(char *o, u128 v) {
    for (int i = 31; i >= 0; i--) { int d = (int)(v & 15); o[i] = "0123456789abcdef"[d]; v >>= 4; }
    o[32] = 0;
}

static int cmp(const void *a, const void *b) {
    u128 x = *(const u128 *)a, y = *(const u128 *)b; return x < y ? -1 : x > y;
}

#define TAPE (1L << 31)

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: dsim MACHINE TARGETS\n"); return 2; }
    const char *s = argv[1];
    int wr[6][2], mv[6][2], nx[6][2];
    if (strlen(s) != 41) { fprintf(stderr, "bad machine\n"); return 2; }
    for (int q = 0; q < 6; q++) for (int b = 0; b < 2; b++) {
        const char *t = s + q * 7 + b * 3;
        if (t[0] == '-') { nx[q][b] = -1; wr[q][b] = 0; mv[q][b] = 1; continue; }
        wr[q][b] = t[0] - '0'; mv[q][b] = t[1] == 'R' ? 1 : -1; nx[q][b] = t[2] - 'A';
    }
    FILE *f = fopen(argv[2], "r"); if (!f) { perror("targets"); return 2; }
    size_t nt = 0, cap = 16; u128 *ts = malloc(cap * sizeof(u128)); char line[4096];
    while (fgets(line, sizeof line, f)) {
        if (line[0] < '0' || line[0] > '9') continue;
        if (nt == cap) { cap *= 2; ts = realloc(ts, cap * sizeof(u128)); }
        ts[nt++] = parse_u128(line);
    }
    fclose(f);
    qsort(ts, nt, sizeof(u128), cmp);
    const u128 B = (((u128)0x3C6EF372FE94F82BULL) << 64 | 0xA54FF53A5F1D36F1ULL) % P;
    unsigned char *tape = calloc(TAPE, 1);
    if (!tape) { fprintf(stderr, "no memory\n"); return 2; }
    long p = TAPE / 2, lo = p, hi = p; int q = 0;
    u128 n = 0;
    for (size_t k = 0; k < nt; k++) {
        u128 t = ts[k];
        while (n < t) {
            /* run in blocks without the 128-bit compare in the inner loop */
            u128 left = t - n; uint64_t blk = left > 100000000 ? 100000000 : (uint64_t)left;
            for (uint64_t i = 0; i < blk; i++) {
                int b = tape[p];
                int nq = nx[q][b];
                if (nq < 0) { printf("HALT 0x%llx%016llx\n", (unsigned long long)((n + i + 1) >> 64), (unsigned long long)(n + i + 1)); return 0; }
                tape[p] = wr[q][b]; p += mv[q][b]; q = nq;
                if (p < lo) lo = p;
                if (p > hi) hi = p;
            }
            n += blk;
            /* the head moves at most blk cells per block; keep a margin */
            if (p < 200000000L || p > TAPE - 200000000L) { printf("TAPE-OVERFLOW\n"); return 1; }
        }
        long a = lo, z = hi;
        u128 hl = 0, hr = 0, pw = 1;
        for (long i = p; i <= z; i++) { if (tape[i]) hr = addm(hr, pw); pw = mulm(pw, B); }
        pw = 1;
        for (long i = p - 1; i >= a; i--) { if (tape[i]) hl = addm(hl, pw); pw = mulm(pw, B); }
        char hs[33], hs2[33]; hex32(hs, hl); hex32(hs2, hr);
        printf("T 0x%llx%016llx %d:%s:%s\n", (unsigned long long)(t >> 64), (unsigned long long)t, q, hs, hs2);
        fflush(stdout);
    }
    return 0;
}
