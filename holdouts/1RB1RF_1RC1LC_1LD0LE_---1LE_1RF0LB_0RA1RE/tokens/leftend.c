/* leftend MACHINE MAXSTEPS: watches the cells next to the leftmost 1 (L1) for the whole run.
 * Prints, per (state, offset from L1, symbol read), how often the head stood there with offset in -2..+3,
 * the cell word from L1 at every left extension (first 16 cells, counted), and the halting route:
 * a halt needs E reading 1 at L1+1. */
#include "tm.h" /* tools/c/tm.h */
#include <string.h>
static long long cnt[10][8][2];
#define NW 4096
static char words[NW][20]; static long long wc[NW]; static int nw;
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long max = atoll(argv[2]);
    tm_tape t; tm_tape_init(&t, 1 << 16); int st = 0; long long lo = 0, ext = 0;
    for (long long s = 0; s < max; s++) {
        long long p = t.head;
        if (p <= t.lo + 40) {
            long long L1 = t.lo; while (L1 <= t.hi && !tm_get(&t, L1)) L1++;
            long long off = p - L1;
            if (off >= -2 && off <= 5) cnt[st][off + 2][tm_get(&t, p)]++;
        }
        if (!tm_step(&m, &t, &st)) { printf("HALT at %lld\n", s); return 0; }
        if (t.lo < lo) {
            lo = t.lo; ext++;
            long long L1 = t.lo; while (!tm_get(&t, L1)) L1++;
            char w[20]; for (int i = 0; i < 16; i++) w[i] = '0' + tm_get(&t, L1 + i); w[16] = 0;
            int j; for (j = 0; j < nw && strcmp(words[j], w); j++);
            if (j == nw && nw < NW) { strcpy(words[nw], w); nw++; }
            if (j < NW) wc[j]++;
        }
    }
    printf("steps %lld, left extensions %lld\n", max, ext);
    for (int s = 0; s < m.n; s++) for (int o = 0; o < 8; o++) for (int y = 0; y < 2; y++)
        if (cnt[s][o][y]) printf("state %c offset %+d read %d: %lld\n", 'A' + s, o - 2, y, cnt[s][o][y]);
    printf("distinct 16-cell words at the left end after a left extension: %d\n", nw);
    for (int j = 0; j < nw; j++) printf("%s %lld\n", words[j], wc[j]);
    return 0;
}
