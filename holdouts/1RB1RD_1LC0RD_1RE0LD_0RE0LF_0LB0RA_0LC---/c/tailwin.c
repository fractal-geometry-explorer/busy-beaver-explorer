/* tailwin MACHINE MAX EVERY LEN: in the windows [j*EVERY, j*EVERY+LEN] (j = 1, 2, ...), print every entry into state F as
   "step head lo tape", the tape from its left end lo to its right end; a line "W step" starts each window.
   Input for py/tailcheck.py. */
#include "../../../tools/c/tm.h"
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m);
    long long N = atoll(argv[2]), E = atoll(argv[3]), L = atoll(argv[4]);
    tm_tape t; tm_tape_init(&t, 1 << 22); int st = 0; long long ws = E, we = E + L; int inw = 0;
    for (long long k = 1; k <= N; k++) {
        if (!tm_step(&m, &t, &st)) { printf("HALT %lld\n", k); return 0; }
        if (k == ws) { printf("W %lld\n", k); inw = 1; }
        if (inw && st == 5) {
            printf("%lld %lld %lld ", k, t.head, t.lo);
            for (long long p = t.lo; p <= t.hi; p++) putchar('0' + tm_get(&t, p));
            putchar('\n');
        }
        if (k == we) { inw = 0; ws += E; we += E; fflush(stdout); }
    }
    return 0;
}
