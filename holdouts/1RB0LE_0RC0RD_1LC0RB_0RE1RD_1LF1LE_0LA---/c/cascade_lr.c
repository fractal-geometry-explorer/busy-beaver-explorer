/* cascade_lr: the Lean map F of lean/Cascade.lean (cascM inside the list, tailM past its end, the merge on a first
 * block 1), iterated from orbit 0 = [1, 1], with the longrun checkpoint contract (/mnt/project-files/notes/long-runs.md).
 * halts_iff: the machine halts from blank tape iff some orbit t = none, which here is "ZERO" (F returns none).
 *
 *   gcc -O2 -o cascade_lr cascade_lr.c
 *   ./cascade_lr run TARGET          resume from $LR_CKPT/state.txt (or ./state.txt), run to map step TARGET
 *   ./cascade_lr trace N             print orbit 0..N (one list per line) for the cross-check with py/cascade_lean.py
 *   ./cascade_lr check               verify a checkpoint: parses, every block >= 1, sum of blocks = 3t + 2
 * Blocks are int64: the sum is 3t + 2, so this is exact to t ~ 3e18.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <time.h>
#include <unistd.h>
typedef long long ll;
#define K 4096
static ll a[K]; static int k;
static ll t, ends, minodd = -1, haltt = -1, maxk;
static unsigned long long dig = 1469598103934665603ULL;
static double secs;
static volatile sig_atomic_t stop_flag;
static void on_term(int s) { (void)s; stop_flag = 1; }

/* one application of F; returns 0, or 1 for none (halt) */
static int F(void) {
  if (a[0] == 0) return 1;
  if (a[0] == 1) {                       /* 1 :: rest -> (hd rest + 3) :: (hd (tl rest) + 1) :: tl (tl rest) */
    ll x = k > 1 ? a[1] : 0, y = k > 2 ? a[2] : 0;
    int nk = k > 2 ? k - 1 : 2;
    for (int i = 2; i + 1 < k; i++) a[i] = a[i + 1];
    a[0] = x + 3; a[1] = y + 1; k = nk; return 0;
  }
  ll u = a[0] - 2; int i = 0;           /* value u + 2 at position i; positions < i hold the halved blocks */
  for (;;) {
    if (i + 1 < k) {                     /* cascM hs u (n :: r) */
      ll n = a[i + 1];
      if (u & 1) {
        a[i] = u / 2 + 1; a[i + 1] = n + u / 2 + 4;
        if (i + 2 < k) a[i + 2] += 1; else a[k++] = 1;
        return 0;
      }
      if (n + u / 2 == 0) return 1;
      a[i] = u / 2 + 1; u = n + u / 2 - 1; i++;
    } else {                             /* tailM hs u */
      if (u & 1) { a[i] = u / 2 + 1; a[i + 1] = u / 2 + 4; a[i + 2] = 1; k = i + 3; return 0; }
      if (u / 2 == 0) return 1;
      if (i == k - 1) { ends++; ll o = u + 2; while (!(o & 1)) o >>= 1; if (minodd < 0 || o < minodd) minodd = o; }
      a[i] = u / 2 + 1; u = u / 2 - 1; i++;
      if (i >= k) k = i + 1;
      if (k >= K - 4) { fprintf(stderr, "list too long\n"); exit(3); }
    }
  }
}

static char path[4096], tmpp[4200];
static void save(int final) {
  snprintf(tmpp, sizeof tmpp, "%s.tmp", path);
  FILE* f = fopen(tmpp, "w"); if (!f) { perror("save"); exit(2); }
  fprintf(f, "CASCADE1\n%lld %d %lld %lld %lld %llu %.1f %lld\n", t, k, ends, minodd, haltt, dig, secs, maxk);
  for (int i = 0; i < k; i++) fprintf(f, "%lld%c", a[i], i + 1 < k ? ' ' : '\n');
  fflush(f); fsync(fileno(f)); fclose(f); rename(tmpp, path);
  const char* d = getenv("LR_CKPT");
  if (d) {
    char p[4200], q[4300]; snprintf(p, sizeof p, "%s/PROGRESS", d); snprintf(q, sizeof q, "%s.tmp", p);
    FILE* g = fopen(q, "w");
    if (g) { fprintf(g, "t=%lld (%.3e map steps) k=%d past-end=%lld minodd=%lld%s dig=%016llx\n", t, (double)t, k, ends,
                     minodd, haltt >= 0 ? " HALT" : (final ? " done" : ""), dig); fclose(g); rename(q, p); }
  }
}
static int load(void) {
  FILE* f = fopen(path, "r"); if (!f) return 0;
  char hdr[32];
  if (fscanf(f, "%31s", hdr) != 1 || strcmp(hdr, "CASCADE1")) { fprintf(stderr, "bad checkpoint\n"); exit(2); }
  if (fscanf(f, "%lld %d %lld %lld %lld %llu %lf %lld", &t, &k, &ends, &minodd, &haltt, &dig, &secs, &maxk) != 8) exit(2);
  for (int i = 0; i < k; i++) if (fscanf(f, "%lld", &a[i]) != 1) exit(2);
  fclose(f); return 1;
}
static int valid(void) {
  ll s = 0; for (int i = 0; i < k; i++) { if (a[i] < 1) return 0; s += a[i]; }
  return k >= 1 && s == 3 * t + 2;
}
static void setpath(void) {
  const char* d = getenv("LR_CKPT");
  snprintf(path, sizeof path, "%s/state.txt", d ? d : ".");
}

int main(int argc, char** argv) {
  if (argc < 2) { fprintf(stderr, "usage: cascade_lr run TARGET | trace N | check\n"); return 1; }
  k = 2; a[0] = 1; a[1] = 1;
  if (!strcmp(argv[1], "trace")) {
    ll N = atoll(argv[2]);
    for (ll s = 0; s <= N; s++) {
      for (int i = 0; i < k; i++) printf("%lld%c", a[i], i + 1 < k ? ' ' : '\n');
      if (F()) { printf("NONE\n"); break; }
    }
    return 0;
  }
  setpath();
  if (!strcmp(argv[1], "check")) {
    if (!load()) { printf("no checkpoint (fresh start is fine)\n"); return 0; }
    if (haltt < 0 && !valid()) { printf("INVALID checkpoint at t=%lld\n", t); return 1; }
    printf("ok t=%lld k=%d\n", t, k); return 0;
  }
  ll target = (ll)atof(argv[2]);
  load();
  if (haltt >= 0) { printf("already halted at t=%lld\n", haltt); return 0; }
  signal(SIGTERM, on_term); signal(SIGINT, on_term);
  time_t t0 = time(NULL), last = t0; double s0 = secs;
  while (t < target && !stop_flag) {
    for (int j = 0; j < 1000000 && t < target; j++) {
      if (F()) { haltt = t; printf("NONE: F(orbit %lld) = none, the machine halts\n", t); save(1); return 0; }
      t++;
    }
    if (k > maxk) maxk = k;
    dig = (dig ^ (unsigned long long)a[0] ^ ((unsigned long long)k << 40)) * 1099511628211ULL;
    time_t now = time(NULL);
    if (now - last >= 240) { secs = s0 + (now - t0); if (!valid()) { fprintf(stderr, "invariant broken\n"); return 4; } save(0); last = now; }
  }
  secs = s0 + (time(NULL) - t0);
  if (!valid()) { fprintf(stderr, "invariant broken\n"); return 4; }
  save(t >= target);
  printf("t=%lld k=%d past-end=%lld minodd=%lld\n", t, k, ends, minodd);
  return t >= target ? 0 : 5;
}
