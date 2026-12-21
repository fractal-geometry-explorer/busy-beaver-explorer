/* Example long job in C: iterate x -> a*x + c (mod 2^64) N times.  The result has a closed form
 * (see lcg_check.py), so a resumed run can be checked exactly.
 * Shows the whole checkpoint contract: resume from $LR_CKPT, write-then-rename, exit 0 only when finished.
 * Usage: lcg N */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef struct { uint64_t magic, n, x; } state_t;
#define MAGIC 0x4c43473031ULL

static void save(const char *dir, const state_t *s, uint64_t N) {
    char tmp[4096], fin[4096];
    snprintf(tmp, sizeof tmp, "%s/state.bin.tmp", dir);      /* 1. write a temp name            */
    snprintf(fin, sizeof fin, "%s/state.bin", dir);
    FILE *f = fopen(tmp, "wb");
    if (!f || fwrite(s, sizeof *s, 1, f) != 1) { perror("checkpoint"); exit(1); }
    fflush(f); fsync(fileno(f)); fclose(f);                  /* 2. flush it to disk             */
    if (rename(tmp, fin)) { perror("rename"); exit(1); }     /* 3. rename over the old one      */
    snprintf(tmp, sizeof tmp, "%s/PROGRESS.tmp", dir);       /* optional one-line note for `status` */
    snprintf(fin, sizeof fin, "%s/PROGRESS", dir);
    f = fopen(tmp, "w");
    if (f) { fprintf(f, "n=%llu of %llu (%.2f%%) x=%016llx\n", (unsigned long long)s->n, (unsigned long long)N,
                     100.0 * s->n / N, (unsigned long long)s->x); fclose(f); rename(tmp, fin); }
}

int main(int argc, char **argv) {
    uint64_t N = strtoull(argc > 1 ? argv[1] : "1000000000", 0, 10);
    const char *dir = getenv("LR_CKPT") ? getenv("LR_CKPT") : ".";
    state_t s = { MAGIC, 0, 1 };
    char path[4096];
    snprintf(path, sizeof path, "%s/state.bin", dir);
    FILE *f = fopen(path, "rb");                             /* resume if a checkpoint is there */
    if (f) {
        if (fread(&s, sizeof s, 1, f) != 1 || s.magic != MAGIC) { fprintf(stderr, "bad checkpoint\n"); return 1; }
        fclose(f);
        printf("resumed at n=%llu\n", (unsigned long long)s.n);
    }
    time_t last = time(0);
    while (s.n < N) {
        uint64_t k = N - s.n < 100000000ULL ? N - s.n : 100000000ULL, x = s.x;
        for (uint64_t i = 0; i < k; i++) x = x * 6364136223846793005ULL + 1442695040888963407ULL;
        s.x = x; s.n += k;
        if (time(0) - last >= 60 || s.n == N) { save(dir, &s, N); last = time(0); }   /* checkpoint every minute */
    }
    printf("FINAL n=%llu x=%016llx\n", (unsigned long long)s.n, (unsigned long long)s.x);
    return 0;                                                /* 0 = the whole job is finished */
}
