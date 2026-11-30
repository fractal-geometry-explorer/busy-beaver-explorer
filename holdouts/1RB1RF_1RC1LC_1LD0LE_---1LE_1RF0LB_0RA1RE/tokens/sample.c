/* sample MACHINE MAXSTEPS EVERY: every EVERY steps print "steps state headoffset cells" (cells lo..hi, head at offset) */
#include "tm.h" /* tools/c/tm.h */
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long max = atoll(argv[2]), ev = atoll(argv[3]);
    tm_tape t; tm_tape_init(&t, 1 << 16); int st = 0;
    for (long long s = 1; s <= max; s++) {
        if (!tm_step(&m, &t, &st)) { printf("HALT\n"); return 0; }
        if (s % ev == 0) { printf("%lld %c %lld ", s, 'A' + st, t.head - t.lo); for (long long p = t.lo; p <= t.hi; p++) putchar('0' + tm_get(&t, p)); putchar('\n'); }
    }
    return 0;
}
