// Starts this table on made-up lists of numbers and counts how many halt.
//   tape: blank, then 1^k [m1] 1^k1 [m2] 1^k2 ... [N] and one of three short ends, with
//   [m] = m ones in a row and 1^k = k single ones, all runs of ones set apart by one 0; head in A on the 0 at the left.
// kind: 0 regular    every m is 1 mod 6, every k behind the first is 0 or 1 mod 6
//       1 near block regular, but the last gap and run before N have remainders as seen near the big block (3, 5, ...)
//       2 any gaps   every m is 1 mod 6, gaps free
//       3 any runs   gaps 0 or 1 mod 6, m free
//       4 free       both free
// usage: lists KIND STARTS STEPS SIZE N SEED      gcc -O2 -o lists lists.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define LEN 4000000
static unsigned char t[LEN];
static const char *M = "1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE";
static long at;
static char text[600];
static int used;
static int rnd(int n) { return rand() % n; }
static void singles(int k) { for (int j = 0; j < k; j++) { t[at] = 1; at += 2; } used += sprintf(text + used, " 1^%d", k); }
static void run(int m) { for (int j = 0; j < m; j++) t[at++] = 1; at++; used += sprintf(text + used, " [%d]", m); }
int main(int argc, char **v) {
    if (argc < 7) return 1;
    int kind = atoi(v[1]), starts = atoi(v[2]), size = atoi(v[4]), n = atoi(v[5]), w[12], d[12], to[12], halts = 0;
    double steps = atof(v[3]);
    srand(atoi(v[6]));
    for (int i = 0; i < 12; i++) {
        const char *p = M + i / 2 * 7 + i % 2 * 3;
        w[i] = p[0] - '0'; d[i] = p[1] == 'R' ? 1 : -1; to[i] = p[2] == '-' ? -1 : p[2] - 'A';
    }
    for (int s = 0; s < starts; s++) {
        long lo = LEN / 2, hi, p = lo;
        at = p + 1; used = 0;
        singles(1 + rnd(12));
        for (int items = rnd(7); items > 0; items--) {
            run(kind >= 3 ? 1 + rnd(6 * size) : 6 * (1 + rnd(size)) + 1);
            singles(kind == 2 || kind == 4 ? rnd(6 * size) : 6 * (1 + rnd(size)) + rnd(2));
        }
        if (kind == 1) {
            int c = rnd(4);
            singles(c > 1 && rnd(2) ? rnd(20) : 6 * rnd(4) + 3);
            run(c == 0 ? 3 : c == 1 ? 6 * (1 + rnd(size)) + 1 : 6 * rnd(3) + (c == 2 ? 3 : 5));
            singles(rnd(14));
        }
        run(n + rnd(n / 2 + 3));
        int end = rnd(3);
        if (end == 2) singles(3);
        if (end) run(2);
        hi = at;
        int q = 0;
        for (double i = 0; i < steps; i++) {
            int k = 2 * q + t[p];
            if (to[k] < 0) { if (halts++ < 5) printf("halts after %.0f steps:%s\n", i, text); break; }
            t[p] = w[k]; p += d[k]; q = to[k];
            if (p < lo) lo = p;
            if (p > hi) hi = p;
            if (p < 2 || p > LEN - 2) { puts("tape too short"); return 1; }
        }
        memset(t + lo, 0, hi - lo + 1);
    }
    printf("kind %d: %d of %d starts halt within %.0f steps\n", kind, halts, starts, steps);
}
