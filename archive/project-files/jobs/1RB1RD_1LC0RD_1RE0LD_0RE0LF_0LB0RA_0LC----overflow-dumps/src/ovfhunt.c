/* ovfhunt MACHINE TARGET: run from blank tape to TARGET steps; at every read of a 1 by state A that starts a burst
   (more than 1e6 steps after the previous one) record the tape then and 3e6 steps later. Longrun checkpoint contract:
   state in $LR_CKPT/state.txt, results in $LR_CKPT/events.txt (whole file replaced), PROGRESS line. Exit 0 at TARGET. */
#include "tm.h"
#include <time.h>
#include <unistd.h>
static char *events; static size_t evlen, evcap;
static void addev(const char *tag, long long k, int st, tm_tape *t) {
    size_t need = evlen + 64 + 2 * (size_t)(t->hi - t->lo + 4);
    if (need > evcap) { evcap = 2 * need; events = realloc(events, evcap); }
    evlen += sprintf(events + evlen, "%s %lld %c %lld ", tag, k, 'A' + st, t->head - t->lo);
    for (long long p = t->lo; p <= t->hi; p++) events[evlen++] = '0' + tm_get(t, p);
    events[evlen++] = '\n'; events[evlen] = 0;
}
static void wfile(const char *dir, const char *name, const char *data, size_t n) {
    char a[4096], b[4096]; snprintf(a, sizeof a, "%s/%s.tmp", dir, name); snprintf(b, sizeof b, "%s/%s", dir, name);
    FILE *f = fopen(a, "w"); fwrite(data, 1, n, f); fflush(f); fsync(fileno(f)); fclose(f); rename(a, b);
}
int main(int argc, char **argv) {
    tm_machine m; tm_parse(argv[1], &m); long long target = atoll(argv[2]);
    const char *dir = getenv("LR_CKPT"); if (!dir) dir = ".";
    long long dl = getenv("LR_DEADLINE") ? atoll(getenv("LR_DEADLINE")) : 0;
    tm_tape t; tm_tape_init(&t, 1 << 20); int st = 0; long long k = 0, last = -10000000, after = -1;
    char fn[4096]; snprintf(fn, sizeof fn, "%s/state.txt", dir);
    FILE *f = fopen(fn, "r");
    if (f) {
        long long head, lo, hi; static char buf[1 << 20];
        if (fscanf(f, "%lld %d %lld %lld %lld %lld %lld %1048575s", &k, &st, &last, &after, &head, &lo, &hi, buf) != 8) { fprintf(stderr, "bad state\n"); return 2; }
        for (long long p = lo; p <= hi; p++) { long long i = p + t.off; t.c[i] = buf[p - lo] - '0'; }
        t.head = head; t.lo = lo; t.hi = hi; fclose(f);
        snprintf(fn, sizeof fn, "%s/events.txt", dir); FILE *g = fopen(fn, "r");
        if (g) { fseek(g, 0, SEEK_END); long n = ftell(g); rewind(g); evcap = n + 1024; events = malloc(evcap); evlen = fread(events, 1, n, g); events[evlen] = 0; fclose(g); }
    }
    if (!events) { evcap = 1024; events = calloc(evcap, 1); }
    time_t lastck = time(0);
    while (k < target) {
        for (int i = 0; i < 100000000 && k < target; i++) {
            if (st == 0 && tm_get(&t, t.head) == 1) { if (k + 1 - last > 1000000) { addev("A1", k + 1, st, &t); after = k + 1 + 3000000; } last = k + 1; }
            if (!tm_step(&m, &t, &st)) { addev("HALT", k + 1, st, &t); wfile(dir, "events.txt", events, evlen); printf("HALT %lld\n", k + 1); return 0; }
            k++;
            if (k == after) { addev("AFTER", k, st, &t); after = -1; }
        }
        time_t now = time(0);
        if (now - lastck > 240 || k >= target || (dl && now > dl - 120)) {
            wfile(dir, "events.txt", events, evlen);
            size_t n = (size_t)(t.hi - t.lo + 1); char *s = malloc(n + 200);
            int w = sprintf(s, "%lld %d %lld %lld %lld %lld %lld ", k, st, last, after, t.head, t.lo, t.hi);
            for (long long p = t.lo; p <= t.hi; p++) s[w++] = '0' + tm_get(&t, p);
            s[w++] = '\n'; wfile(dir, "state.txt", s, w); free(s);
            char pg[200]; int pn = sprintf(pg, "steps=%lld width=%lld events=%ld\n", k, t.hi - t.lo + 1, (long)evlen);
            wfile(dir, "PROGRESS", pg, pn); lastck = now;
        }
    }
    return 0;
}
