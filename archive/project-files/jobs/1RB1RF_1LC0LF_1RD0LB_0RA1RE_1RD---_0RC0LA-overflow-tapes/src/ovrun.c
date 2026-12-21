/* ovrun: run 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA (or any machine) to N steps with longrun checkpoints, and dump
 * the whole tape (tm_print) each time the head reaches the leftmost visited cell, at most once per 10^6 steps
 * (the overflows of the counter: the carry runs off the far end of the tape).  Files in $LR_CKPT:
 *   state.bin  (step, state, tape), ev_<step>.txt (one per left-end visit), PROGRESS.
 * usage: ovrun MACHINE N */
#include "tm.h"
#include <time.h>
#include <unistd.h>
static const char *dir;
static void wfile(const char *name, const void *buf, size_t n) {
    char tmp[4096], fin[4096];
    snprintf(tmp, sizeof tmp, "%s/%s.tmp", dir, name); snprintf(fin, sizeof fin, "%s/%s", dir, name);
    FILE *f = fopen(tmp, "wb"); if (!f || fwrite(buf, 1, n, f) != n) { perror("write"); exit(1); }
    fflush(f); fsync(fileno(f)); fclose(f); if (rename(tmp, fin)) { perror("rename"); exit(1); }
}
typedef struct { long long magic, k, st, head, lo, hi, nlast; } hdr_t;
#define MAGIC 0x4f5652554e31LL
static void save(tm_tape *t, long long k, int st, long long last) {
    hdr_t h = { MAGIC, k, st, t->head, t->lo, t->hi, last };
    long long n = t->hi - t->lo + 1;
    size_t sz = sizeof h + n;
    unsigned char *buf = malloc(sz); memcpy(buf, &h, sizeof h);
    for (long long p = t->lo; p <= t->hi; p++) buf[sizeof h + (p - t->lo)] = (unsigned char)tm_get(t, p);
    wfile("state.bin", buf, sz); free(buf);
    char pr[256]; int m = snprintf(pr, sizeof pr, "k=%lld len=%lld\n", k, n); wfile("PROGRESS", pr, m);
}
int main(int argc, char **argv) {
    tm_machine m; if (argc < 3 || tm_parse(argv[1], &m)) { fprintf(stderr, "usage: ovrun MACHINE N\n"); return 1; }
    long long N = (long long)atof(argv[2]);
    dir = getenv("LR_CKPT") ? getenv("LR_CKPT") : ".";
    tm_tape t; tm_tape_init(&t, 1 << 20);
    long long k = 0, last = -10000000; int st = 0;
    char path[4096]; snprintf(path, sizeof path, "%s/state.bin", dir);
    FILE *f = fopen(path, "rb");
    if (f) {
        hdr_t h; if (fread(&h, sizeof h, 1, f) != 1 || h.magic != MAGIC) { fprintf(stderr, "bad ckpt\n"); return 1; }
        long long n = h.hi - h.lo + 1;
        while (t.size < 2 * n + 1024) tm_grow(&t);
        t.lo = h.lo; t.hi = h.hi; t.head = h.head;
        while (t.lo + t.off < 0 || t.hi + t.off >= t.size) tm_grow(&t);
        for (long long p = h.lo; p <= h.hi; p++) { int c = fgetc(f); if (c == EOF) { fprintf(stderr, "short ckpt\n"); return 1; } t.c[p + t.off] = (unsigned char)c; }
        fclose(f); k = h.k; st = (int)h.st; last = h.nlast;
        fprintf(stderr, "resumed at %lld\n", k);
    }
    time_t lt = time(0);
    while (k < N) {
        long long lo = t.lo;
        k++;
        if (!tm_step(&m, &t, &st)) { char b[64]; int n = snprintf(b, 64, "halted %lld\n", k); wfile("HALTED", b, n); save(&t, k, st, last); return 0; }
        if (t.head == t.lo && k - last > 1000000) {
            last = k;
            char name[64]; snprintf(name, 64, "ev_%lld.txt", k);
            char *buf; size_t sz; FILE *mf = open_memstream(&buf, &sz);
            fprintf(mf, "%lld ", k); tm_print(&m, &t, st, mf); fclose(mf);
            wfile(name, buf, sz); free(buf);
            fprintf(stderr, "left end at %lld (lo moved %lld)\n", k, lo - t.lo);
        }
        if ((k & 0xffffff) == 0 && time(0) - lt >= 120) { save(&t, k, st, last); lt = time(0); }
    }
    save(&t, k, st, last);
    printf("done %lld\n", k);
    return 0;
}
