/* firsttok MACHINE MAXSTEPS: at each left extension, the state and the first token (cells from the leftmost 1 up to
 * the first 00, run-length "3.5"), with counts of each (state, token) and of each transition between consecutive ones */
#include "tm.h" /* tools/c/tm.h */
#include <string.h>
#define NK 4096
static char key[NK][96]; static long long kc[NK]; static int nk;
static int tr[NK][64], trn[NK]; static long long trc[NK][64];
static int find(const char *k) { int j; for (j = 0; j < nk && strcmp(key[j], k); j++); if (j == nk) { strcpy(key[nk++], k); } return j; }
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long max = atoll(argv[2]);
    tm_tape t; tm_tape_init(&t, 1 << 16); int st = 0; long long lo = 0; int prev = -1;
    for (long long s = 0; s < max; s++) {
        if (!tm_step(&m, &t, &st)) { printf("HALT at %lld\n", s); return 0; }
        if (t.lo < lo) {
            lo = t.lo; long long p = t.lo; while (!tm_get(&t, p)) p++;
            char k[96]; int n = sprintf(k, "%c ", 'A' + st), run = 0;
            while (n < 80) {
                if (tm_get(&t, p)) { run++; p++; continue; }
                n += sprintf(k + n, "%d", run); run = 0;
                if (!tm_get(&t, p + 1)) break;
                k[n++] = '.'; k[n] = 0; p++;
            }
            int j = find(k); kc[j]++;
            if (prev >= 0) { int i; for (i = 0; i < trn[prev] && tr[prev][i] != j; i++); if (i == trn[prev] && i < 64) { tr[prev][i] = j; trn[prev]++; } if (i < 64) trc[prev][i]++; }
            prev = j;
        }
    }
    printf("distinct (state, first token): %d\n", nk);
    for (int j = 0; j < nk; j++) { printf("[%d] %s  x%lld  ->", j, key[j], kc[j]); for (int i = 0; i < trn[j]; i++) printf(" %d(%lld)", tr[j][i], trc[j][i]); printf("\n"); }
    return 0;
}
