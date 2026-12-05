// endpert: does a letter change near the right end reach the left end?  (README.md, "The two ends are coupled")
// usage: endpert MACHINE STEPS OFF TRIPS W
// Runs MACHINE to STEPS, then to the next left visit (head within 6 cells of the leftmost cell after being more than
// 80 away). A copy of the tape gets one legal letter change: the first block boundary 1 0 1 at least OFF cells left of
// the rightmost cell is filled, which merges 1^(4k+3) 0 1^(4j+3) 0 into 1^(4(k+j+1)+3) 0 (one letter s becomes c).
// Both copies then run TRIPS more left visits; for each it prints whether the leftmost W cells are equal.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define WW (1 << 22)
typedef struct { unsigned char t[WW]; long h, lo, hi; int st; long long i; } R;
static int ns[6][2], mv[6][2], wr[6][2];
static R a, b;
static int step(R *r) {
    int c = r->t[r->h], n = ns[r->st][c];
    if (n < 0) { printf("HALT\n"); exit(0); }
    r->t[r->h] = wr[r->st][c]; r->h += mv[r->st][c]; r->st = n;
    if (r->h < r->lo) r->lo = r->h;
    if (r->h > r->hi) r->hi = r->h;
    r->i++;
    return 1;
}
static void visit(R *r) {
    int arm = 0;
    for (;;) { step(r); if (r->h - r->lo > 80) arm = 1; if (arm && r->h <= r->lo + 6) return; }
}
int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: endpert MACHINE STEPS OFF TRIPS W\n"); return 1; }
    char *tm = argv[1]; long long S = atoll(argv[2]); int OFF = atoi(argv[3]), TR = atoi(argv[4]), W = atoi(argv[5]);
    for (int s = 0; s < 6; s++) for (int q = 0; q < 2; q++) {
        char *p = tm + s * 7 + q * 3;
        if (p[0] == '-') { ns[s][q] = -1; continue; }
        wr[s][q] = p[0] - '0'; mv[s][q] = p[1] == 'R' ? 1 : -1; ns[s][q] = p[2] - 'A';
    }
    a.h = a.lo = a.hi = WW / 2;
    while (a.i < S) step(&a);
    visit(&a);
    memcpy(&b, &a, sizeof(R));
    long x = b.hi - OFF;
    while (!(b.t[x] == 0 && b.t[x - 1] == 1 && b.t[x + 1] == 1)) x--;
    b.t[x] = 1;
    printf("step %lld: tape %ld cells, letter change %ld cells from the right end\n", a.i, a.hi - a.lo + 1, a.hi - x);
    for (int k = 0; k < TR; k++) {
        visit(&a); visit(&b);
        int eq = a.lo == b.lo && !memcmp(a.t + a.lo, b.t + b.lo, W);
        printf("visit %d: leftmost %d cells %s\n", k + 1, W, eq ? "equal" : "differ");
    }
    return 0;
}
