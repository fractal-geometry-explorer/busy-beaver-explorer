/* runcfg MACHINE MAXSTEPS < lines "STATE cells" (head on the first cell): prints the halting step or -1 per line */
#include "tm.h" /* tools/c/tm.h */
static char buf[1 << 22];
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long max = atoll(argv[2]);
    while (fgets(buf, sizeof buf, stdin)) {
        char S; int n = 0; if (sscanf(buf, "%c %n", &S, &n) < 1) continue;
        char *c = buf + n; long long L = strcspn(c, "\n");
        tm_tape t; tm_tape_init(&t, 4 * L + 1024);
        for (long long i = 0; i < L; i++) if (c[i] == '1') { long long p = i; while (p + t.off >= t.size) tm_grow(&t); t.c[p + t.off] = 1; }
        t.lo = 0; t.hi = L - 1; t.head = 0; int st = S - 'A', h = 0;
        long long r = tm_run(&m, &t, &st, max, &h);
        printf("%lld\n", h ? r : -1LL); fflush(stdout); tm_tape_free(&t);
    }
    return 0;
}
