/* stackhunt: the loop of lean/Stacks.lean as a long hunt for a halt, for the longrun tool.
 *
 *   stackhunt START_FILE STEPS        run from the state in $LR_CKPT/state.txt, or else from START_FILE, until the count of
 *                                     machine steps passes STEPS; state and PROGRESS written every minute and on SIGTERM
 *   stackhunt START_FILE 0 --verify   read the state and print its size
 *
 * State file, text:  c u ns nw  then the numbers of S (bottom first), then the segments m g of W (last first, g = -1).
 * One turn is as in c/stacks.c.  The count c is the lower bound for the machine's steps proved in lean/Stacks.lean; it
 * misses only a few steps at each of the rare turns at two 1s side by side.  If the run gets stuck the machine halts:
 * the state before is written to STUCK.txt and the program ends.
 */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CAP (1 << 22)
typedef struct { int32_t m, g; } seg;
static int32_t S[CAP];
static seg W[CAP];
static int64_t c, ns, nw, near2;
static int32_t u;
static volatile sig_atomic_t term;
static void on_term(int s) { (void)s; term = 1; }

static void path(char *p, const char *name) {
    const char *d = getenv("LR_CKPT");
    snprintf(p, 900, "%s/%s", d ? d : ".", name);
}

static void save(const char *name) {
    char p[1000], q[1010];
    path(p, name); snprintf(q, sizeof q, "%s.tmp", p);
    FILE *f = fopen(q, "w");
    if (!f) { perror(q); exit(2); }
    fprintf(f, "%lld %d %lld %lld %lld\n", (long long)c, u, (long long)ns, (long long)nw, (long long)near2);
    for (int64_t i = 0; i < ns; i++) fprintf(f, "%d ", S[i]);
    fprintf(f, "\n");
    for (int64_t i = 0; i < nw; i++) fprintf(f, "%d %d ", W[i].m, W[i].g);
    fprintf(f, "\n");
    if (fclose(f) || rename(q, p)) { perror(p); exit(2); }
}

static int load(const char *p) {
    FILE *f = fopen(p, "r");
    if (!f) return 0;
    long long a, b, d, e;
    int ok = fscanf(f, "%lld %d %lld %lld %lld", &a, &u, &b, &d, &e) == 5 && b >= 0 && d >= 1 && b < CAP && d < CAP;
    c = a; ns = b; nw = d; near2 = e;
    for (int64_t i = 0; ok && i < ns; i++) ok = fscanf(f, "%d", &S[i]) == 1;
    for (int64_t i = 0; ok && i < nw; i++) ok = fscanf(f, "%d %d", &W[i].m, &W[i].g) == 2;
    fclose(f);
    if (!ok || W[0].g != -1) { fprintf(stderr, "bad state file %s\n", p); exit(2); }
    return 1;
}

static void progress(const char *what) {
    char p[1000], q[1010];
    path(p, "PROGRESS"); snprintf(q, sizeof q, "%s.tmp", p);
    FILE *f = fopen(q, "w");
    if (!f) return;
    fprintf(f, "%s after %lld steps, %lld numbers, %lld segments, %lld turns at two 1s\n", what, (long long)c, (long long)ns, (long long)nw, (long long)near2);
    if (!fclose(f)) rename(q, p);
}

/* T rounds; 0 if stuck, with the state before the stuck turn */
static int rounds(int64_t T) {
    for (int64_t t = 0; t < T; t++) {
        seg *w = &W[nw - 1];
        int64_t m = w->m;
        int32_t g = w->g;
        if (g == 1) { c += 2 * m + 3; S[ns++] = u; u = m; nw--; }
        else if (g == 0) {
            if (m == 0) return 0;
            seg *y = w - 1;
            if (y->g == -1 && y->m == 0) { y->m = u + 2; nw--; }
            else {
                if (y->m == 0) return 0;
                y->m--;
                *w = (seg){u + 2, m - 1};
            }
            c += 1; near2++;
            u = 0;
        } else if (ns == 0) {
            c += 4 * m + 2 * u + 21;
            if (g > 0) w->g -= 2;
            W[nw++] = (seg){1, u + 1};
            u = 0;
        } else {
            int64_t j = S[--ns];
            if (g == -1) { c += 4 * m + 2 * u + 2 * j + 23; W[nw++] = (seg){j + 2, u + 1}; u = 0; }
            else if (u == 0) {
                if (g >= 4) { c += 8 * m + 6 * j + 57; w->g -= 4; W[nw++] = (seg){2, j + 3}; }
                else { c += 4 * m + 4 * j + 30; w->g -= 2; S[ns++] = 0; u = j + 2; }
            } else if (u == 2) {
                w->g -= 2;
                if (ns == 0) { c += 4 * m + 2 * j + 27; W[nw++] = (seg){j + 2, 3}; u = 0; }
                else { int64_t i = S[ns - 1]; c += 4 * m + 8 * j + 4 * i + 72; S[ns - 1] = 0; S[ns++] = i + 2; u = j + 2; }
            } else { c += 4 * m + 2 * u + 2 * j + 23; w->g -= 2; W[nw++] = (seg){j + 2, u + 1}; u = 0; }
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: see the comment at the top\n"); return 1; }
    char p[1000];
    path(p, "state.txt");
    if (!load(p) && !load(argv[1])) { fprintf(stderr, "no start state\n"); return 2; }
    if (argc > 3) { printf("ok c=%lld ns=%lld nw=%lld\n", (long long)c, (long long)ns, (long long)nw); return 0; }
    double lim = strtod(argv[2], 0);
    signal(SIGTERM, on_term); signal(SIGINT, on_term);
    time_t last = time(0);
    while (c < lim && !term) {
        if (!rounds(1 << 22)) {
            save("STUCK.txt"); save("state.txt"); progress("HALT");
            printf("STUCK after %lld steps: the machine halts\n", (long long)c);
            return 0;
        }
        if (ns > CAP / 2 || nw > CAP / 2) { fprintf(stderr, "stacks full\n"); return 2; }
        if (time(0) - last >= 60) { save("state.txt"); progress("no halt"); last = time(0); }
    }
    save("state.txt");
    progress(term ? "no halt" : "done, no halt");
    return term ? 143 : 0;
}
