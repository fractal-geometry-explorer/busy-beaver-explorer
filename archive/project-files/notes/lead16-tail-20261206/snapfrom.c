/* snapfrom MACHINE STEP0 STATE HEADIDX TAPE LEN EVERY: print "step state head tape" every EVERY steps */
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long k0 = atoll(argv[2]); int st = argv[3][0] - 'A';
    long long hd = atoll(argv[4]); const char *tp = argv[5]; long long L = atoll(argv[6]), E = atoll(argv[7]);
    tm_tape t; tm_tape_init(&t, 1 << 22); long long n = strlen(tp);
    for (long long p = 0; p < n; p++) t.c[p + t.off] = tp[p] - '0';
    t.lo = 0; t.hi = n - 1; t.head = hd;
    for (long long k = 0; k <= L; k++) {
        if (k % E == 0) { printf("%lld %c %lld ", k0 + k, 'A' + st, t.head); for (long long p = 0; p <= t.hi; p++) putchar('0' + tm_get(&t, p)); putchar('\n'); }
        if (!tm_step(&m, &t, &st)) { printf("HALT %lld\n", k0 + k); return 0; }
    }
    return 0;
}
