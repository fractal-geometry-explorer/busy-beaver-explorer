/* stepcount: the pass map of 1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD from blank tape, with the exact number of
 * machine steps.
 *
 *   stepcount N       lines "pass n ones S steps T" for n = 1, 10, 100, ... and N; pass 0 is [2, 2] at step 17
 *
 * The map is `next` of lean/Pass.lean (lists nearest first).  The cost of a pass is py/stepcount.py's formula, fitted to
 * the machine and tested against it (tests/test_stepcount.py), not proved.  Block lengths are 64-bit: N below 10^18.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;
enum { MAXK = 64 };

static void put128(u128 x) {
    char b[64]; int i = 63;
    b[i] = 0;
    do { b[--i] = '0' + (int)(x % 10); x /= 10; } while (x);
    fputs(b + i, stdout);
}

/* r rounds of the zigzag that grow a block of A ones */
static u128 rounds(u64 r, u64 A) { return (u128)r * r + 2 * (u128)r * A + 7 * (u128)r; }

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: stepcount N\n"); return 1; }
    u64 N = strtoull(argv[1], 0, 10), y[2 * MAXK] = {2, 2}, out[2 * MAXK], g[MAXK], next_print = 1;
    int k = 2;
    u128 t = 17;
    for (u64 n = 0; n <= N; n++) {
        if (n == next_print || n == N) {
            u64 ones = 0;
            for (int i = 0; i < k; i++) ones += y[i];
            printf("pass %llu ones %llu steps ", n, ones); put128(t); putchar('\n'); fflush(stdout);
            if (n == next_print) next_print *= 10;
        }
        if (k > MAXK - 4) { puts("too many blocks"); return 2; }
        y[k] = y[k + 1] = y[k + 2] = 0;             /* the blank on the left */
        int m = 0;
        if (y[0] % 2 == 0) {
            u64 r = y[0] / 2 + 2;
            t += rounds(r, y[1]) - 1;
            out[m++] = y[1] + r; out[m++] = y[2] + r;
            for (int i = 3; i < k; i++) out[m++] = y[i];
        } else {
            int ng = 0, j = 1;
            g[ng++] = (y[0] + 3) / 2;
            for (; j < k && y[j] % 2 == 0; j++) g[ng++] = y[j] / 2 - 1;     /* blocks are at least 1 */
            if (j == k) { printf("halt in pass %llu\n", n); return 0; }
            if (y[j] == 1) { printf("stop block of 1 in pass %llu\n", n); return 0; }
            u64 r = (y[j] - 1) / 2;
            t += rounds(r, y[j + 1]) - 1;
            for (int i = 0; i < ng; i++) t += rounds(g[i], 0) + 6;
            for (int i = 0; i < ng; i++) out[m++] = g[i] + (i ? g[i - 1] + 2 : 0);
            out[m++] = y[j + 1] + r + g[ng - 1] + 2;
            out[m++] = y[j + 2] + r;
            for (int i = j + 3; i < k; i++) out[m++] = y[i];
        }
        while (m && out[m - 1] == 0) m--;
        memcpy(y, out, m * sizeof(u64));
        k = m;
    }
    return 0;
}
