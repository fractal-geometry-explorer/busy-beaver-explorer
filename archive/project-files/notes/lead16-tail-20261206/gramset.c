/* gramset MACHINE N K k T0: from step T0 to N, record every (k+1)-gram at the boundary of each side of the window of
   half-width K (left: cells h-K-1-k..h-K-1, read left to right; right: cells h+K+1+k..h+K+1, read right to left).
   Prints "L bits" / "R bits" lines (far..near). */
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
#include <stdint.h>
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long N = atoll(argv[2]); int K = atoi(argv[3]), k = atoi(argv[4]); long long T0 = atoll(argv[5]);
    int G = k + 1; uint64_t sz = 1ULL << G; uint8_t *seenL = calloc(sz / 8 + 1, 1), *seenR = calloc(sz / 8 + 1, 1);
    tm_tape t; tm_tape_init(&t, 1 << 22); int st = 0;
    for (long long s = 1; s <= N; s++) {
        if (!tm_step(&m, &t, &st)) { printf("HALT %lld\n", s); return 0; }
        if (s < T0) continue;
        uint64_t g = 0; long long h = t.head;
        for (long long p = h - K - G; p <= h - K - 1; p++) g = (g << 1) | tm_get(&t, p);
        seenL[g >> 3] |= 1 << (g & 7);
        g = 0; for (long long p = h + K + G; p >= h + K + 1; p--) g = (g << 1) | tm_get(&t, p);
        seenR[g >> 3] |= 1 << (g & 7);
    }
    for (int side = 0; side < 2; side++) { uint8_t *S = side ? seenR : seenL;
        for (uint64_t g = 0; g < sz; g++) if (S[g >> 3] >> (g & 7) & 1) { putchar(side ? 'R' : 'L'); putchar(' '); for (int i = G - 1; i >= 0; i--) putchar('0' + (g >> i & 1)); putchar('\n'); } }
    return 0;
}
