/* consec MACHINE START COUNT: from the first left extension at or after START, print the whole tape at COUNT consecutive left extensions */
#include "tm.h" /* tools/c/tm.h */
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long T = atoll(argv[2]); int cnt = atoi(argv[3]);
    tm_tape t; tm_tape_init(&t, 1 << 16); int st = 0; long long s = 0, lo = 0;
    while (cnt > 0) {
        tm_step(&m, &t, &st); s++;
        if (t.lo < lo) { lo = t.lo; if (s >= T) { printf("%lld %c ", s, 'A' + st); for (long long p = t.lo; p <= t.hi; p++) putchar('0' + tm_get(&t, p)); putchar('\n'); cnt--; } }
    }
}
