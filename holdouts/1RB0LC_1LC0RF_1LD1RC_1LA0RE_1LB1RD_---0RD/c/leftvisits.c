// leftvisits: the leftmost W cells at every left visit (head within 6 cells of the leftmost cell after being more
// than 80 away).  usage: leftvisits MACHINE STEPS W   prints: head offset, state, cells
// Used with the determinism count in README.md ("The two ends are coupled").
#include <stdio.h>
#include <stdlib.h>
#define WW (1 << 23)
static unsigned char t[WW];
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: leftvisits MACHINE STEPS W\n"); return 1; }
    char *tm = argv[1]; long long N = atoll(argv[2]); int W = atoi(argv[3]);
    int ns[6][2], mv[6][2], wr[6][2];
    for (int s = 0; s < 6; s++) for (int q = 0; q < 2; q++) {
        char *p = tm + s * 7 + q * 3;
        if (p[0] == '-') { ns[s][q] = -1; continue; }
        wr[s][q] = p[0] - '0'; mv[s][q] = p[1] == 'R' ? 1 : -1; ns[s][q] = p[2] - 'A';
    }
    long h = WW / 2, lo = h, hi = h; int st = 0, arm = 0;
    for (long long i = 0; i < N; i++) {
        int b = t[h], n = ns[st][b];
        if (n < 0) { printf("HALT %lld\n", i + 1); return 0; }
        t[h] = wr[st][b]; h += mv[st][b]; st = n;
        if (h < lo) lo = h;
        if (h > hi) hi = h;
        if (h - lo > 80) arm = 1;
        if (arm && h <= lo + 6) {
            arm = 0; printf("%ld %c ", h - lo, 'A' + st);
            for (int q = 0; q < W; q++) putchar('0' + t[lo + q]);
            putchar('\n');
        }
    }
    return 0;
}
