// Hunter for the one-number map f of the halving-marker machine 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---.
// A single tape is 0 0 (1 0)^(n-1) 1 with C on the left 0; f(n) is the n of the next single tape.  f is computed with
// the exact accelerator tools/c/rleaccel.cpp (block size 2 with the back symbol), started on the single tape and
// stopped at the first sampled configuration after the next one (9 steps after it: 1 1 0 1 B> (0 1)^(m-1)).
//   c2hunt orbit N_END          n -> f(n) from n = 2 (the run from blank tape) until n >= N_END
//   c2hunt scan N0 N1           f(n) for every n in [N0, N1)
//   c2hunt table N0 N1          print n f(n) steps for n in [N0, N1]
// orbit and scan follow the longrun checkpoint contract (state in $LR_CKPT/state.txt, default directory .).
#define main rle_main
#include "../../../tools/c/rleaccel.cpp"
#undef main
#include <unistd.h>
static Sim *sp; static U256 laststeps;
// f(n), or -2 halt, -3 accelerator stopped, -4 macro limit
static long long F(long long n) {
    Sim &s = *sp;
    s.L.clear(); s.R.clear(); s.L.push_back(Run{0, INF}); s.R.push_back(Run{0, INF}); if (n > 1) s.R.push_back(Run{1, (i128)(n - 1)});
    s.q = (2 << 2) | 1; s.d = -1; s.steps = U256(); s.halted = 0; s.nonhalt = 0; s.overflow_ = false; s.past.clear();
    uint64_t m0 = s.nmacro; long long res;
    while (true) {
        s.run(s.nmacro + 1);
        if (s.halted) { res = -2; break; }
        if (s.nonhalt || s.overflow_) { res = -3; break; }
        if (s.q == 5 && s.d == 1 && s.L.size() == 2 && s.L[1].sym == 3 && s.L[1].cnt == 1 && s.nmacro > m0 + 1
            && (s.R.size() == 1 || (s.R.size() == 2 && s.R[1].sym == 1))) { res = s.R.size() == 1 ? 1 : (long long)s.R[1].cnt + 1; break; }
        if (s.nmacro - m0 > 2000000000ULL) { res = -4; break; }
    }
    laststeps = s.steps; return res;
}
struct St { char mode[8]; long long n, end, calls, bad; long long hist[64]; long long maxj, argmax; unsigned long long dig; char badinfo[200]; };
static const char *dir;
static void save(const St &t, bool done) {
    char tmp[4096], fin[4096]; snprintf(tmp, sizeof tmp, "%s/state.txt.tmp", dir); snprintf(fin, sizeof fin, "%s/state.txt", dir);
    FILE *f = fopen(tmp, "w"); if (!f) { perror("checkpoint"); exit(1); }
    fprintf(f, "%s %lld %lld %lld %lld %lld %lld %016llx\n", t.mode, t.n, t.end, t.calls, t.bad, t.maxj, t.argmax, t.dig);
    for (int j = 0; j < 64; j++) fprintf(f, "%lld%c", t.hist[j], j == 63 ? '\n' : ' ');
    fprintf(f, "%s\n", t.badinfo[0] ? t.badinfo : "-");
    fflush(f); fsync(fileno(f)); fclose(f); if (rename(tmp, fin)) { perror("rename"); exit(1); }
    snprintf(tmp, sizeof tmp, "%s/PROGRESS.tmp", dir); snprintf(fin, sizeof fin, "%s/PROGRESS", dir);
    f = fopen(tmp, "w");
    if (f) { fprintf(f, "%s n=%lld end=%lld calls=%lld stops=%lld maxj=%lld at %lld dig=%016llx%s%s%s\n", t.mode, t.n, t.end, t.calls, t.bad, t.maxj, t.argmax, t.dig,
                     t.badinfo[0] ? " FIRST STOP: " : "", t.badinfo, done ? " DONE" : ""); fclose(f); rename(tmp, fin); }
}
static bool load(St &t) {
    char fin[4096]; snprintf(fin, sizeof fin, "%s/state.txt", dir); FILE *f = fopen(fin, "r"); if (!f) return false;
    bool ok = fscanf(f, "%7s %lld %lld %lld %lld %lld %lld %llx", t.mode, &t.n, &t.end, &t.calls, &t.bad, &t.maxj, &t.argmax, &t.dig) == 8;
    for (int j = 0; ok && j < 64; j++) ok = fscanf(f, "%lld", &t.hist[j]) == 1;
    if (ok) { ok = fscanf(f, " %199[^\n]", t.badinfo) == 1; if (ok && strcmp(t.badinfo, "-") == 0) t.badinfo[0] = 0; }
    fclose(f); if (!ok) { fprintf(stderr, "bad checkpoint\n"); exit(1); } return true;
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: c2hunt orbit N_END | scan N0 N1 | table N0 N1\n"); return 2; }
    parse("1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---");
    Sim s(2, 1); sp = &s;
    if (strcmp(argv[1], "table") == 0) {
        for (long long n = atoll(argv[2]); n <= atoll(argv[3]); n++) { long long r = F(n); if (r == -2) printf("%lld HALT %s\n", n, dec(laststeps).c_str()); else printf("%lld %lld %s\n", n, r, dec(laststeps).c_str()); }
        return 0;
    }
    dir = getenv("LR_CKPT") ? getenv("LR_CKPT") : ".";
    bool orbit = strcmp(argv[1], "orbit") == 0;
    St t; memset(&t, 0, sizeof t); t.dig = 1469598103934665603ULL;
    if (!load(t)) { strcpy(t.mode, orbit ? "orbit" : "scan"); t.n = orbit ? 2 : atoll(argv[2]); t.end = orbit ? atoll(argv[2]) : atoll(argv[3]); }
    else if (strcmp(t.mode, orbit ? "orbit" : "scan")) { fprintf(stderr, "checkpoint is for another mode\n"); return 1; }
    time_t last = time(0); int tick = 0;
    while (t.n < t.end && !(orbit && t.bad)) {
        long long r = F(t.n); t.calls++;
        if (r < 0) {
            t.bad++;
            if (!t.badinfo[0]) snprintf(t.badinfo, sizeof t.badinfo, "n=%lld %s steps=%s", t.n, r == -2 ? "HALT" : r == -3 ? "ACCEL-STOP" : "MACRO-LIMIT", dec(laststeps).c_str());
            printf("STOP n=%lld code=%lld steps=%s\n", t.n, r, dec(laststeps).c_str()); fflush(stdout);
            if (orbit) break;
        } else {
            long long dl = r - t.n;
            if (dl <= 0 || dl % 3) { t.bad++; if (!t.badinfo[0]) snprintf(t.badinfo, sizeof t.badinfo, "n=%lld f=%lld NOT-N+3J", t.n, r); if (orbit) break; }
            else { long long j = dl / 3; t.hist[j < 63 ? j : 63]++; if (j > t.maxj) { t.maxj = j; t.argmax = t.n; } t.dig = (t.dig ^ (unsigned long long)r) * 1099511628211ULL; }
        }
        t.n = orbit ? r : t.n + 1;
        if (++tick >= 20000) { tick = 0; if (time(0) - last >= 120) { save(t, false); last = time(0); } }
    }
    save(t, true);
    printf("FINAL %s n=%lld calls=%lld stops=%lld maxj=%lld dig=%016llx %s\n", t.mode, t.n, t.calls, t.bad, t.maxj, t.dig, t.badinfo);
    return 0;
}
