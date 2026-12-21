/* xprof MACHINE LEN T1 T2 ...: in each window [Ti, Ti+LEN] count, for every cell p, the steps that move the head
   right from p to p+1; print "W Ti lo hi" then "p count tape[p]" lines. */
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long L = atoll(argv[2]); int n = argc - 3, j = 0;
    long long *T = malloc(sizeof(long long) * n); for (int i = 0; i < n; i++) T[i] = atoll(argv[3 + i]);
    tm_tape t; tm_tape_init(&t, 1 << 22); int st = 0; int inw = 0;
    static long long cnt[1 << 16]; long long base = 0;
    for (long long k = 1; j < n; k++) {
        long long h0 = t.head;
        if (!tm_step(&m, &t, &st)) { printf("HALT %lld\n", k); return 0; }
        if (k == T[j]) { inw = 1; memset(cnt, 0, sizeof cnt); base = t.lo - 100; }
        if (inw && t.head == h0 + 1) cnt[h0 - base]++;
        if (inw && k == T[j] + L) {
            printf("W %lld %lld %lld\n", T[j], t.lo, t.hi);
            for (long long p = t.lo; p <= t.hi; p++) printf("%lld %lld %d\n", p - t.lo, cnt[p - base], tm_get(&t, p));
            inw = 0; j++; fflush(stdout);
        }
    }
    return 0;
}
