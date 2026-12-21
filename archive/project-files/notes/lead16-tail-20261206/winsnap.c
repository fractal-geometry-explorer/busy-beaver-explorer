/* winat MACHINE LEN T1 T2 ...: print every F entry in [Ti, Ti+LEN] as "step head lo tape" with "W Ti" headers (Ti ascending). */
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long L = atoll(argv[2]), E = atoll(argv[3]); int n = argc - 4, j = 0;
    long long *T = malloc(sizeof(long long) * n); for (int i = 0; i < n; i++) T[i] = atoll(argv[4 + i]);
    tm_tape t; tm_tape_init(&t, 1 << 22); int st = 0; int inw = 0;
    for (long long k = 1; j < n; k++) {
        if (!tm_step(&m, &t, &st)) { printf("HALT %lld\n", k); return 0; }
        if (k == T[j]) { printf("W %lld\n", k); inw = 1; }
        if (inw && (k - T[j]) % E == 0) { printf("%lld %lld %lld ", k, t.head, t.lo); for (long long p = t.lo; p <= t.hi; p++) putchar('0' + tm_get(&t, p)); putchar('\n'); }
        if (inw && k == T[j] + L) { inw = 0; j++; fflush(stdout); }
    }
    return 0;
}
