/* dentry MACHINE LEN T: in [T,T+LEN], count steps that put the head in state D moving right onto cell p with the
   three cells left of p equal to 0 1 0 (the start of a tail read); print "p count" and the tape at T+LEN. */
#include "/home/user/busy-beaver-explorer/tools/c/tm.h"
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long L = atoll(argv[2]), T = atoll(argv[3]);
    tm_tape t; tm_tape_init(&t, 1 << 22); int st = 0; static long long cnt[1 << 16]; long long base = 0;
    for (long long k = 1; k <= T + L; k++) {
        long long h0 = t.head;
        if (!tm_step(&m, &t, &st)) { printf("HALT %lld\n", k); return 0; }
        if (k == T) base = t.lo - 100;
        if (k > T && st == 3 && t.head == h0 + 1 && tm_get(&t, t.head - 1) == 0 && tm_get(&t, t.head - 2) == 1 && tm_get(&t, t.head - 3) == 0) cnt[t.head - base]++;
    }
    for (long long p = t.lo; p <= t.hi; p++) if (cnt[p - base]) printf("%lld %lld\n", p - t.lo, cnt[p - base]);
    printf("TAPE "); for (long long p = t.lo; p <= t.hi; p++) putchar('0' + tm_get(&t, p)); putchar('\n');
    return 0;
}
