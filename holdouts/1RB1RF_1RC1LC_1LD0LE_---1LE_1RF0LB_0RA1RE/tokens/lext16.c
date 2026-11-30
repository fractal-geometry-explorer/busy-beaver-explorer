/* lext MACHINE MAXSTEPS: one line per left extension: steps, state, first token, next 3 tokens, steps since the
 * previous left extension, and how far right of the leftmost cell the head went in between */
#include "tm.h" /* tools/c/tm.h */
static int tok(tm_tape *t, long long *p, char *k) {   /* reads a token at *p (first cell is 1), advances past its 0s */
    int n = 0, run = 0; k[0] = 0;
    for (;;) {
        if (tm_get(t, *p)) { run++; (*p)++; continue; }
        n += sprintf(k + n, "%d", run); run = 0;
        if (!tm_get(t, *p + 1)) break;
        k[n++] = '.'; k[n] = 0; (*p)++;
        if (n > 80) break;
    }
    int z = 0; while (*p <= t->hi && !tm_get(t, *p)) { (*p)++; z++; }
    if (z != 2) n += sprintf(k + n, "(%d)", z);
    return n;
}
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long max = atoll(argv[2]);
    tm_tape t; tm_tape_init(&t, 1 << 16); int st = 0; long long lo = 0, last = 0, far = 0;
    for (long long s = 0; s < max; s++) {
        if (!tm_step(&m, &t, &st)) { printf("HALT at %lld\n", s); return 0; }
        if (t.head - t.lo > far) far = t.head - t.lo;
        if (t.lo < lo) {
            lo = t.lo; long long p = t.lo; while (!tm_get(&t, p)) p++; long long lead = p - t.lo;
            char k[16][128]; for (int i = 0; i < 16; i++) tok(&t, &p, k[i]);
            printf("%lld lead%lld %c %s |", s + 1, lead, (char)(65 + st), k[0]); for (int i = 1; i < 16; i++) printf(" %s", k[i]); printf(" | %lld %lld\n", s + 1 - last, far);
            last = s + 1; far = 0;
        }
    }
    return 0;
}
