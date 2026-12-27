/* The event map (lean/EventMap.lean, `visit`) with the step bound of lean/Cost.lean: every dealt block with third j adds 6 (j - 2)^2.
 * Prints the list and the bound of the piece after every PIECE visits; these are the numbers in lean/Long.lean.
 * gcc -O2 -o pieces c/pieces.c && ./pieces 4294967296 536870912      (100 seconds)                                  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;

static void show(u128 w) {
    char s[50]; int i = 49; s[i] = 0;
    do s[--i] = '0' + (int)(w % 10); while (w /= 10);
    puts(s + i);
}

int main(int argc, char **argv) {
    static u64 l[4096], m[4096];
    long total = argc > 1 ? atol(argv[1]) : 1 << 20, piece = argc > 2 ? atol(argv[2]) : total;
    int n = 2;
    u128 w = 0;
    l[0] = 7; l[1] = 2;
    for (long i = 1; i <= total; i++) {
        int k = 1, o = 0;                       /* l[k] is the next block */
        u64 cur = l[0];
#define BLOCK(k) ((k) < n ? l[k] : 0)
        if (cur == 2) {
            m[o++] = BLOCK(1) + 5; m[o++] = BLOCK(2) + 2; k = 3;
        } else {
            for (;;) {
                u64 j = cur / 3, r = cur % 3, q = j > 2 ? j - 2 : 0;
                w += (u128)6 * q * q;
                if (r == 1) {
                    m[o++] = j + 1; cur = BLOCK(k) + 2 * j; k++;
                    if (cur < 4 || cur == 5) { printf("outside the map at visit %ld\n", i); return 1; }
                    continue;
                }
                if (r == 2) { m[o++] = j - 1; m[o++] = BLOCK(k) + 2 * j + 5; k++; }
                else { m[o++] = j; m[o++] = BLOCK(k) + 2 * j; m[o++] = BLOCK(k + 1) + 2; k += 2; }
                break;
            }
            m[0]++;
        }
        while (k < n) m[o++] = l[k++];
        n = o; memcpy(l, m, n * sizeof *l);
        if (i % piece == 0) {
            printf("%ld [", i);
            for (int z = 0; z < n; z++) printf("%llu%s", l[z], z < n - 1 ? ", " : "] ");
            show(w); w = 0;
        }
    }
}
