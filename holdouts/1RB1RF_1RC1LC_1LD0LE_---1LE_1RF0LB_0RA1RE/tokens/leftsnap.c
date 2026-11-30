/* leftsnap MACHINE T1 T2 ...: for each checkpoint T (ascending), run to the first step >= T at which the head
 * extends the visited cells on the left, and print "STEPS STATE HEAD LO HI cells" (cells lo..hi as 0/1). */
#include "tm.h" /* tools/c/tm.h */
int main(int argc, char **argv) {
    tm_machine m; if (tm_parse(argv[1], &m)) return 1;
    tm_tape t; tm_tape_init(&t, 1 << 16); int st = 0; long long steps = 0;
    for (int i = 2; i < argc; i++) {
        long long T = atoll(argv[i]);
        long long lo = t.lo; int armed = 0;
        for (;;) {
            if (steps >= T) armed = 1;
            if (!tm_step(&m, &t, &st)) { printf("%lld HALT\n", steps); return 0; }
            steps++;
            if (t.lo < lo) { lo = t.lo; if (armed) break; }
        }
        printf("%lld %c %lld %lld %lld ", steps, 'A' + st, t.head, t.lo, t.hi);
        for (long long p = t.lo; p <= t.hi; p++) putchar('0' + tm_get(&t, p));
        putchar('\n'); fflush(stdout);
    }
    return 0;
}
