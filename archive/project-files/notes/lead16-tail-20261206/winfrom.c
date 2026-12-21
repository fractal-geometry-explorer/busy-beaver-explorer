/* winfrom MACHINE STEP0 STATE HEADIDX TAPE SKIP LEN: start from TAPE (cells 0..n-1, head at HEADIDX), run SKIP steps, then print F entries for LEN steps. */
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long k0 = atoll(argv[2]); int st = argv[3][0] - 'A';
    long long hd = atoll(argv[4]); const char *tp = argv[5]; long long S = atoll(argv[6]), L = atoll(argv[7]);
    tm_tape t; tm_tape_init(&t, 1 << 22); long long n = strlen(tp);
    for (long long p = 0; p < n; p++) t.c[p + t.off] = tp[p] - '0';
    t.lo = 0; t.hi = n - 1; t.head = hd;
    printf("W %lld\n", k0 + S);
    for (long long k = 1; k <= S + L; k++) {
        if (!tm_step(&m, &t, &st)) { printf("HALT %lld\n", k0 + k); return 0; }
        if (k > S && st == 5) { printf("%lld %lld %lld ", k0 + k, t.head, t.lo); for (long long p = t.lo; p <= t.hi; p++) putchar('0' + tm_get(&t, p)); putchar('\n'); }
    }
    return 0;
}
