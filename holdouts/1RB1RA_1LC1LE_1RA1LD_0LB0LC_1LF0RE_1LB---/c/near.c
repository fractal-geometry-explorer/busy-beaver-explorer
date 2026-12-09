/* near: direct simulation of 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB--- from blank tape for N steps, counting the
 * visits of state B to a 1, those with a 0 on the left (0 B>1) and those with 1 0 on the left (1 0 B>1, which
 * halts two steps later: B1 1LE, E0 1LF, F1 halt).  usage: near N */
#include <stdio.h>
#include <stdlib.h>
static const unsigned char W[6][2] = {{1, 1}, {1, 1}, {1, 1}, {0, 0}, {1, 0}, {1, 1}};
static const int Dd[6][2] = {{1, 1}, {-1, -1}, {1, -1}, {-1, -1}, {-1, 1}, {-1, 0}};
static const int S[6][2] = {{1, 0}, {2, 4}, {0, 3}, {1, 2}, {5, 4}, {1, -1}};
#define SZ (1 << 16)
static unsigned char tape[SZ];
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: near N\n"); return 1; }
    long long N = atoll(argv[1]), h = SZ / 2, be = 0, be0 = 0, be10 = 0;
    int st = 0;
    for (long long k = 0; k < N; k++) {
        int r = tape[h];
        if (st == 1 && r == 1) {
            be++;
            if (tape[h - 1] == 0) { be0++; if (tape[h - 2] == 1) be10++; }
        }
        int ns = S[st][r];
        if (ns < 0) { printf("HALT %lld\n", k + 1); return 0; }
        tape[h] = W[st][r]; h += Dd[st][r]; st = ns;
        if (h < 2 || h >= SZ - 2) { printf("tape overflow at %lld\n", k); return 1; }
    }
    printf("steps %lld: B on a 1 %lld times, with 0 on its left %lld, with 1 0 on its left %lld\n", N, be, be0, be10);
    return 0;
}
