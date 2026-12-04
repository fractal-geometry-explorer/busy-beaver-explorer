/* Event map of 1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB: a port of evT/arr/event in lean/Events.lean (same
   as py/evmap.py, validated there against the plain machine), with big run lengths in GMP, plus the era skip for
   chains of `odd` events.  No gmp.h on this box: the few GMP entry points are declared by hand and the binary is
   linked against libgmp.so.10.
   build: gcc -O2 -o evmap evmap.c /lib/x86_64-linux-gnu/libgmp.so.10
   run:   ./evmap SECONDS [CKPTDIR [TARGET]]  prints progress lines; stops (exit 0) when the right block reaches
                                       10^TARGET digits... i.e. log10(c) >= TARGET, or on an unmodelled anchor (state
                                       printed and written to CKPTDIR/RESULT); exit 10 when SECONDS/LR_DEADLINE pass.
          ./evmap -n EVENTS            run exactly EVENTS lean events (odd chains counted per event; a chain that
                                       would overshoot is stepped singly) and print a state digest.
   Checkpoint: if CKPTDIR given (or $LR_CKPT set), state is saved there every 5 minutes and resumed at start. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <signal.h>
#include <unistd.h>

typedef struct { int _mp_alloc; int _mp_size; unsigned long *_mp_d; } mpz_struct;
typedef mpz_struct mpz_t[1];
void __gmpz_init(mpz_t);
void __gmpz_clear(mpz_t);
void __gmpz_set(mpz_t, const mpz_t);
void __gmpz_set_ui(mpz_t, unsigned long);
void __gmpz_add(mpz_t, const mpz_t, const mpz_t);
void __gmpz_add_ui(mpz_t, const mpz_t, unsigned long);
void __gmpz_sub_ui(mpz_t, const mpz_t, unsigned long);
void __gmpz_mul_ui(mpz_t, const mpz_t, unsigned long);
void __gmpz_addmul_ui(mpz_t, const mpz_t, unsigned long);
void __gmpz_fdiv_q_2exp(mpz_t, const mpz_t, unsigned long);
unsigned long __gmpz_fdiv_ui(const mpz_t, unsigned long);
int __gmpz_cmp_ui(const mpz_t, unsigned long);
size_t __gmpz_sizeinbase(const mpz_t, int);
size_t __gmpz_out_raw(FILE *, const mpz_t);
size_t __gmpz_inp_raw(mpz_t, FILE *);
#define Z_init __gmpz_init
#define Z_set __gmpz_set
#define Z_setu __gmpz_set_ui
#define Z_add __gmpz_add
#define Z_addu __gmpz_add_ui
#define Z_subu __gmpz_sub_ui
#define Z_addmul __gmpz_addmul_ui
#define Z_shr __gmpz_fdiv_q_2exp
#define Z_modu __gmpz_fdiv_ui
#define Z_cmpu __gmpz_cmp_ui

typedef struct { long g; mpz_t b; } Run;
typedef struct { Run *r; int n, cap; } Side;   /* nearest run LAST */

static void s_init(Side *s) { s->n = 0; s->cap = 16; s->r = malloc(sizeof(Run) * 16); for (int i = 0; i < 16; i++) Z_init(s->r[i].b); }
static Run *s_top(Side *s) { return &s->r[s->n - 1]; }
static Run *s_pushrun(Side *s, long g) {
  if (s->n == s->cap) { s->r = realloc(s->r, sizeof(Run) * s->cap * 2); for (int i = s->cap; i < 2 * s->cap; i++) Z_init(s->r[i].b); s->cap *= 2; }
  Run *t = &s->r[s->n++]; t->g = g; Z_setu(t->b, 0); return t;
}
static void s_poprun(Side *s) { s->n--; }
/* cell k (0 = nearest) */
static int cell(Side *s, long k) {
  for (int i = s->n - 1; i >= 0; i--) {
    Run *t = &s->r[i];
    if (k < t->g) return 0; k -= t->g;
    if (Z_cmpu(t->b, (unsigned long)k) > 0) return 1;
    k -= (long)__gmpz_fdiv_ui(t->b, 1UL << 62) /* b small here: b <= k */;
  }
  return 0;
}
static void pop(Side *s) {
  while (s->n) {
    Run *t = s_top(s);
    if (t->g > 0) { t->g--; return; }
    if (Z_cmpu(t->b, 2) >= 0) { Z_subu(t->b, t->b, 1); return; }
    if (Z_cmpu(t->b, 1) == 0) { s_poprun(s); return; }
    s_poprun(s);
  }
}
static void push1s_z(Side *s, const mpz_t n) {
  if (s->n && s_top(s)->g == 0) { Z_add(s_top(s)->b, s_top(s)->b, n); return; }
  if (Z_cmpu(n, 0) == 0) return;
  Run *t = s_pushrun(s, 0); Z_set(t->b, n);
}
static void push1s(Side *s, unsigned long n) {
  if (s->n && s_top(s)->g == 0) { Z_addu(s_top(s)->b, s_top(s)->b, n); return; }
  if (n == 0) return;
  Run *t = s_pushrun(s, 0); Z_setu(t->b, n);
}
static void push0s(Side *s, long n) { if (s->n) s_top(s)->g += n; }

static Side L, R;      /* state is always C at an anchor */
static mpz_t m, c, tmp;
static unsigned long long nev = 0, ncall = 0;
static unsigned long long cnt[16];
enum { E_ZEROE, E_ZEROO, E_ZERO, E_ONEE, E_ONEO, E_ONE, E_FOLD, E_ODD, E_SHIFT, E_TWO, E_SPLIT, E_ARRPASS };
static const char *ename[] = {"zeroE", "zeroO", "zero", "oneE", "oneO", "one", "fold", "odd", "shift", "two", "split", "arrpass"};

/* arr: L is the side behind the carrier, R holds Z.  returns 0 if unmodelled */
static int arr(void) {
  for (;;) {
    if (R.n == 0) { Run *t = s_pushrun(&R, 1); Z_setu(t->b, 3); return 1; }
    Run *t = s_top(&R);
    if (t->g == 1 && Z_cmpu(t->b, 2) >= 0) {
      Z_set(tmp, t->b); s_poprun(&R); push0s(&L, 1); push1s_z(&L, tmp); cnt[E_ARRPASS]++; continue;
    }
    if (t->g == 2) { t->g = 1; Z_addu(t->b, t->b, 3); return 1; }
    if (t->g >= 3) { t->g -= 2; Run *u = s_pushrun(&R, 1); Z_setu(u->b, 3); return 1; }
    return 0;
  }
}
static void pushR(long g, const mpz_t b) { Run *t = s_pushrun(&R, g); Z_set(t->b, b); }

static unsigned long long maxevents = ~0ULL;
/* one call: returns number of lean events (>=1), 0 if unmodelled.  m, c taken from L, R tops. */
static long event(void) {
  if (R.n == 0 || s_top(&R)->g != 1) return 0;
  Z_set(c, s_top(&R)->b); s_poprun(&R);              /* R is now Z */
  if (L.n && s_top(&L)->g == 0) { Z_set(m, s_top(&L)->b); s_poprun(&L); } else Z_setu(m, 0);  /* L is now Y */
  Side *Y = &L;
  if (cell(Y, 0)) return 0;
  int m0 = Z_cmpu(m, 0) == 0, m1 = Z_cmpu(m, 1) == 0;
  if (m0 || m1) {
    if (cell(Y, 1)) {
      pop(Y);
      if (!(Y->n && s_top(Y)->g == 0)) return 0;
      mpz_t a; Z_init(a); Z_set(a, s_top(Y)->b); s_poprun(Y);     /* Y is Y' */
      if (cell(Y, 0)) { __gmpz_clear(a); return 0; }
      if (Z_modu(a, 2) == 0) {
        cnt[m0 ? E_ZEROE : E_ONEE]++;
        if (!(Z_cmpu(a, 2) >= 0 && Z_cmpu(c, 2) >= 0)) { __gmpz_clear(a); return 0; }
        pop(Y); if (m1) Z_addu(a, a, 1);
        push1s_z(Y, a); push0s(Y, 1); push1s_z(Y, c);
        __gmpz_clear(a);
        return arr() ? 1 : 0;
      } else {
        cnt[m0 ? E_ZEROO : E_ONEO]++;
        pop(Y); pushR(1, c); Z_addu(a, a, m0 ? 1 : 2); pushR(1, a); __gmpz_clear(a);
        return 1;
      }
    }
    if (m0) {
      cnt[E_ZERO]++;
      if (Z_cmpu(c, 3) < 0) return 0;
      pop(Y); pop(Y); push1s(Y, 1); push0s(Y, 3); Z_subu(c, c, 3); push1s_z(Y, c);
      return arr() ? 1 : 0;
    } else {
      cnt[E_ONE]++;
      if (Z_cmpu(c, 2) < 0) return 0;
      pop(Y); pop(Y); push1s(Y, 1); push0s(Y, 1); push1s_z(Y, c);
      return arr() ? 1 : 0;
    }
  }
  if (Z_modu(m, 2) == 1) {
    if (Y->n == 0) {
      cnt[E_FOLD]++;
      Run *t = s_pushrun(Y, 0); Z_setu(t->b, 1);
      Z_shr(tmp, m, 1); Z_addmul(c, tmp, 3); pushR(1, c);
      return 1;
    }
    /* odd chain */
    Run *t = s_top(Y);
    if (t->g < 1) { fprintf(stderr, "unnormalized Y\n"); exit(5); }
    unsigned long k = t->g;
    Z_subu(tmp, m, 1); Z_shr(tmp, tmp, 1);
    if (Z_cmpu(tmp, k) < 0) k = Z_modu(tmp, 1UL << 62);
    if (k > maxevents - nev) k = maxevents - nev;
    if (k < 1) k = 1;
    cnt[E_ODD] += k;
    t->g -= k;
    Z_subu(m, m, 2 * k);
    push1s_z(Y, m);
    Z_addu(c, c, 3 * k); pushR(1, c);
    return (long)k;
  }
  if (cell(Y, 1) || cell(Y, 2)) {
    cnt[E_SHIFT]++;
    pop(Y); pushR(2, c); Z_subu(m, m, 1); pushR(1, m);
    return 1;
  }
  if (Z_cmpu(m, 2) == 0) {
    cnt[E_TWO]++;
    pop(Y); pop(Y); pop(Y); push1s(Y, 2); push0s(Y, 2); Z_addu(c, c, 1); pushR(1, c);
    return 1;
  }
  cnt[E_SPLIT]++;
  unsigned long r4 = Z_modu(m, 4);
  Z_shr(tmp, m, 2);
  pop(Y); pop(Y); pop(Y); push1s_z(Y, tmp); push0s(Y, 3); push1s(Y, r4);
  Z_addmul(c, tmp, 3); pushR(1, c);
  return 1;
}

/* digest: FNV over runs (g, b mod 2^61-1, bitlength) */
static unsigned long long digest(void) {
  unsigned long long h = 1469598103934665603ULL;
  Side *ss[2] = {&L, &R};
  for (int k = 0; k < 2; k++) {
    for (int i = 0; i < ss[k]->n; i++) {
      unsigned long long v[3] = {(unsigned long long)ss[k]->r[i].g, Z_modu(ss[k]->r[i].b, 2305843009213693951UL), __gmpz_sizeinbase(ss[k]->r[i].b, 2)};
      for (int j = 0; j < 3; j++) { h ^= v[j]; h *= 1099511628211ULL; }
    }
    h ^= 0xabcdef; h *= 1099511628211ULL;
  }
  return h;
}
static void print_state(FILE *f) {
  Side *ss[2] = {&L, &R};
  const char *nm[2] = {"L", "R"};
  for (int k = 0; k < 2; k++) {
    fprintf(f, "%s:", nm[k]);
    for (int i = ss[k]->n - 1; i >= 0; i--) {
      size_t bl = __gmpz_sizeinbase(ss[k]->r[i].b, 2);
      if (bl < 60) fprintf(f, " (%ld,%lu)", ss[k]->r[i].g, Z_modu(ss[k]->r[i].b, 1UL << 62));
      else fprintf(f, " (%ld,~2^%zu b%%64=%lu)", ss[k]->r[i].g, bl, Z_modu(ss[k]->r[i].b, 64));
    }
    fprintf(f, "%s", k ? "\n" : "  ");
  }
}

static const char *ckdir = NULL;
static double log10max = 0, log10c_last = 0;
static void save(void) {
  if (!ckdir) return;
  char fn[4096], fn2[4096];
  snprintf(fn, sizeof fn, "%s/state.bin.tmp", ckdir); snprintf(fn2, sizeof fn2, "%s/state.bin", ckdir);
  FILE *f = fopen(fn, "wb");
  fwrite(&nev, 8, 1, f); fwrite(&ncall, 8, 1, f); fwrite(cnt, 8, 16, f); fwrite(&log10max, 8, 1, f);
  Side *ss[2] = {&L, &R};
  for (int k = 0; k < 2; k++) {
    fwrite(&ss[k]->n, 4, 1, f);
    for (int i = 0; i < ss[k]->n; i++) { fwrite(&ss[k]->r[i].g, 8, 1, f); __gmpz_out_raw(f, ss[k]->r[i].b); }
  }
  fflush(f); fsync(fileno(f)); fclose(f); rename(fn, fn2);
  snprintf(fn, sizeof fn, "%s/PROGRESS.tmp", ckdir); snprintf(fn2, sizeof fn2, "%s/PROGRESS", ckdir);
  f = fopen(fn, "w");
  fprintf(f, "events=%llu calls=%llu log10(max c)=%.1f digest=%016llx\n", nev, ncall, log10max, digest());
  fclose(f); rename(fn, fn2);
}
static int load(void) {
  if (!ckdir) return 0;
  char fn[4096]; snprintf(fn, sizeof fn, "%s/state.bin", ckdir);
  FILE *f = fopen(fn, "rb"); if (!f) return 0;
  if (fread(&nev, 8, 1, f) != 1) { fclose(f); return 0; }
  fread(&ncall, 8, 1, f); fread(cnt, 8, 16, f); fread(&log10max, 8, 1, f);
  Side *ss[2] = {&L, &R};
  for (int k = 0; k < 2; k++) {
    int n; fread(&n, 4, 1, f); ss[k]->n = 0;
    for (int i = 0; i < n; i++) { long g; fread(&g, 8, 1, f); Run *t = s_pushrun(ss[k], g); __gmpz_inp_raw(t->b, f); }
  }
  fclose(f); return 1;
}
static volatile sig_atomic_t stop = 0;
static void onterm(int s) { (void)s; stop = 1; }

int main(int argc, char **argv) {
  s_init(&L); s_init(&R); Z_init(m); Z_init(c); Z_init(tmp);
  double T = 1e18;
  if (argc > 2 && !strcmp(argv[1], "-check")) {   /* verify a checkpoint: loads, is an anchor, digest = PROGRESS */
    ckdir = argv[2];
    if (!load()) { printf("no state\n"); return 1; }
    if (R.n == 0 || s_top(&R)->g != 1) { printf("not an anchor\n"); return 1; }
    char fn[4096]; snprintf(fn, sizeof fn, "%s/PROGRESS", ckdir); FILE *f = fopen(fn, "r");
    if (!f) { printf("no PROGRESS\n"); return 1; }
    char buf[512] = {0}; fread(buf, 1, 511, f); fclose(f);
    char want[64]; snprintf(want, sizeof want, "digest=%016llx", digest());
    if (!strstr(buf, want)) { printf("digest mismatch\n"); return 1; }
    printf("ok %s", buf); return 0;
  }
  if (argc > 2 && !strcmp(argv[1], "-n")) maxevents = strtoull(argv[2], 0, 10);
  else if (argc > 1) T = atof(argv[1]);
  if (argc > 2 && strcmp(argv[1], "-n")) ckdir = argv[2];
  double target = 1e300;
  if (argc > 3 && strcmp(argv[1], "-n")) target = atof(argv[3]);
  if (!ckdir) ckdir = getenv("LR_CKPT");
  if (maxevents != ~0ULL) ckdir = NULL;
  signal(SIGTERM, onterm);
  if (!load()) {
    /* first anchor: 1 C> 0 1 1 1 */
    Run *t = s_pushrun(&L, 0); Z_setu(t->b, 1);
    t = s_pushrun(&R, 1); Z_setu(t->b, 3);
  } else fprintf(stderr, "resumed at events=%llu\n", nev);
  time_t t0 = time(0), lastp = t0, lasts = t0;
  const char *dl = getenv("LR_DEADLINE"); double deadline = dl ? atof(dl) - 90 : 1e18;
  while (nev < maxevents) {
    long k = event();
    if (k == 0) {
      printf("UNMODELLED anchor after %llu lean events (%llu calls). state before the failed event was consumed; m,c and remainder:\n", nev, ncall);
      print_state(stdout);
      printf("m bits %zu c bits %zu\n", __gmpz_sizeinbase(m, 2), __gmpz_sizeinbase(c, 2));
      save();
      if (ckdir) { char fn[4096]; snprintf(fn, sizeof fn, "%s/RESULT", ckdir); FILE *f = fopen(fn, "w");
        fprintf(f, "UNMODELLED anchor after %llu lean events\n", nev); print_state(f); fclose(f); }
      return 0;
    }
    nev += k; ncall++;
    if ((ncall & 1023) == 0) {
      double lc = (double)__gmpz_sizeinbase(s_top(&R)->b, 2) * 0.30103;
      if (lc > log10max) log10max = lc;
      log10c_last = lc;
      time_t now = time(0);
      if (now - lastp >= 30) {
        lastp = now;
        printf("t=%lds events=%llu calls=%llu log10(c)~%.0f max %.0f runs L=%d R=%d\n", (long)(now - t0), nev, ncall, lc, log10max, L.n, R.n);
        fflush(stdout);
      }
      if (now - lasts >= 300) { lasts = now; save(); }
      if (now - t0 >= T || now >= deadline || stop) { save(); printf("stopped (time)\n"); break; }
      if (lc >= target) {
        save(); printf("TARGET reached\n");
        if (ckdir) { char fn[4096]; snprintf(fn, sizeof fn, "%s/RESULT", ckdir); FILE *f = fopen(fn, "w");
          fprintf(f, "target log10(c) >= %.0f reached after %llu lean events, no unmodelled anchor\n", target, nev); fclose(f); }
        return 0;
      }
    }
  }
  double lc = (double)__gmpz_sizeinbase(s_top(&R)->b, 2) * 0.30103; if (lc > log10max) log10max = lc;
  printf("END events=%llu calls=%llu log10(maxc)~%.1f digest=%016llx\n", nev, ncall, log10max, digest());
  for (int i = 0; i < 12; i++) printf(" %s=%llu", ename[i], cnt[i]);
  printf("\n"); print_state(stdout);
  return (maxevents != ~0ULL) ? 0 : 10;
}
