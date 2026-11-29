// vstream.c: the E-event map of a vampire-family core (see orbit.c), iterated far past what fits in memory.
//
// orbit.c iterates K passes by divide and conquer on n mod 2^(K+1); its top level holds numbers of about 0.8 K
// bits, so it needs hundreds of GB for K near 7*10^11.  Here the state between chunks is
//     X_j = n_j mod 2^(KT - j + 1)          (n_j: the block length at pass j; KT: the last pass of interest)
// kept in a file of 64-bit limbs (little endian), at most about 0.37 KT bits.  A chunk of k passes (k a multiple
// of 64) is
//   1. (c', B) = solve(c, X_j mod 2^(k+1), k)          (in memory, exactly orbit.c's recursion)
//   2. X_{j+k} = ((3^k X_j + B) >> k) mod 2^(KT-j-k+1)    (one streaming pass over the file, in place)
// Step 2 is exact because k passes need n only mod 2^(k+1) and 3^k n + B_k = 2^k n_{j+k}; the k low bits it
// drops are checked to be zero.  Big products use FLINT's threaded FFT.
//
// usage:  [MACH=..] [C0=..] [N0=..] vstream DIR init KT LOG2L
//         vstream DIR run [CHUNKS]
// DIR holds X.bin, meta (j, context, KT, L, limbs), counts (context, visits, first pass), log.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <fcntl.h>
#include <unistd.h>
#include <gmp.h>
#include <flint/flint.h>
#include <flint/mpn_extras.h>

static const char *MACH;
static int nx[6][2], wr[6][2], mv[6][2];
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

// ---- big products ----
static void bigmul(mpz_t r, const mpz_t a0, const mpz_t b0) {
  const mpz_srcptr a = mpz_size(a0) >= mpz_size(b0) ? a0 : b0, b = a == a0 ? b0 : a0;
  size_t an = mpz_size(a), bn = mpz_size(b);
  if (bn < 4000) { mpz_mul(r, a, b); return; }
  mpz_t t; mpz_init(t);
  mp_limb_t *p = mpz_limbs_write(t, an + bn);
  flint_mpn_mul(p, mpz_limbs_read(a), an, mpz_limbs_read(b), bn);
  size_t n = an + bn; while (n && !p[n - 1]) n--;
  mpz_limbs_finish(t, n);
  mpz_swap(r, t); mpz_clear(t);
}

// 3^e, with the powers 3^(2^i) (2^i <= 2^30) cached
static mpz_t p2c[31]; static int p2ok[31];
static void pow3(mpz_t r, unsigned long e) {
  if (e < 100000) { mpz_ui_pow_ui(r, 3, e); return; }
  if (!(e & (e - 1))) {
    int i = __builtin_ctzl(e);
    if (i <= 30 && p2ok[i]) { mpz_set(r, p2c[i]); return; }
    mpz_t h; mpz_init(h); pow3(h, e / 2); bigmul(r, h, h); mpz_clear(h);
    if (i <= 30) { mpz_init_set(p2c[i], r); p2ok[i] = 1; }
    return;
  }
  // e = 2^t + rest
  unsigned long top = 1UL << (63 - __builtin_clzl(e));
  mpz_t a, b; mpz_init(a); mpz_init(b); pow3(a, top); pow3(b, e - top); bigmul(r, a, b); mpz_clear(a); mpz_clear(b);
}

// ---- one E-pass by direct simulation (orbit.c) ----
#define TS 8192
static unsigned char T[TS];
static int epass(const char *ctx, long n, char *out, long *n2) {
  memset(T, 0, TS);
  long h = TS / 2, L = strlen(ctx), lo, hi;
  for (long i = 0; i < L; i++) T[h - L + i] = ctx[i] - '0';
  for (long i = 0; i < n; i++) T[h + i] = 1;
  lo = h - L; hi = h + n;
  int st = 4, p1 = -1, p2 = -1;
  for (long k = 1; k < 100000000; k++) {
    int b = T[h], s = nx[st][b];
    if (s < 0) return 1;
    T[h] = wr[st][b]; h += mv[st][b]; p2 = p1; p1 = st * 2 + b; st = s;
    if (h < lo) lo = h;
    if (h > hi) hi = h;
    if (h <= 2 || h >= TS - 2) { fprintf(stderr, "tape overflow %s\n", ctx); exit(2); }
    if (st == 4 && T[h] && p1 == 7 && p2 != 9) {
      long r = h; while (r <= hi && T[r]) r++;
      long q = r; while (q <= hi && !T[q]) q++;
      if (q > hi && r - h > n) {
        long a = lo; while (a < h && !T[a]) a++;
        long m = 0; for (long i = a; i < h; i++) out[m++] = '0' + T[i];
        out[m] = 0; *n2 = r - h; return 0;
      }
    }
  }
  fprintf(stderr, "no event %s\n", ctx); exit(2);
}

// ---- context table (orbit.c, plus the first pass of each context) ----
#define MAXC 200000
#define CL 120
static char ctxs[MAXC][CL];
static int nctx = 0, nxtc[MAXC][2];
static int del[MAXC][4];
static unsigned long long cnt[MAXC];
static long long first[MAXC];
#define HS (1 << 19)
static int htab[HS];
static unsigned hsh(const char *s) { unsigned h = 2166136261u; while (*s) h = (h ^ (unsigned char)*s++) * 16777619u; return h & (HS - 1); }
static int cid(const char *s) {
  unsigned h = hsh(s);
  while (htab[h]) { if (!strcmp(ctxs[htab[h] - 1], s)) return htab[h] - 1; h = (h + 1) & (HS - 1); }
  if (nctx >= MAXC || strlen(s) >= CL) { fprintf(stderr, "context table full or context too long: %s\n", s); exit(2); }
  strcpy(ctxs[nctx], s); nxtc[nctx][0] = nxtc[nctx][1] = -2; first[nctx] = -1; htab[h] = nctx + 1;
  return nctx++;
}
static void fill(int c) {
  char o1[CL + 64], o2[CL + 64]; long m1, m2;
  int nb[2] = {-3, -3};
  for (int r = 0; r < 4; r++) {
    int b = (r == 1 || r == 2);
    long n1 = 40 + r + 4 * strlen(ctxs[c]), n2 = n1 + 40;
    int h1 = epass(ctxs[c], n1, o1, &m1), h2 = epass(ctxs[c], n2, o2, &m2);
    if (h1 != h2) { fprintf(stderr, "inconsistent halt %s %d\n", ctxs[c], r); exit(2); }
    int id;
    if (h1) { id = -1; del[c][r] = 0; }
    else {
      long d1 = 2 * m1 - 3 * n1, d2 = 2 * m2 - 3 * n2;
      if (strcmp(o1, o2) || d1 != d2) { fprintf(stderr, "inconsistent rule %s %d\n", ctxs[c], r); exit(2); }
      id = cid(o1); del[c][r] = (int)d1;
    }
    if (nb[b] != -3 && nb[b] != id) { fprintf(stderr, "c' depends on more than b: %s\n", ctxs[c]); exit(2); }
    nb[b] = id;
  }
  nxtc[c][0] = nb[0]; nxtc[c][1] = nb[1];
}

// ---- the recursion (orbit.c) ----
static long long passes_done = 0, halt_at = -1;
static int halt_ctx = -1, halt_r = -1, maxlen = 0;

static int leaf(int c, uint64_t x, int k, unsigned __int128 *B) {
  unsigned __int128 b = 0;
  int bits = k + 1;
  for (int i = 0; i < k; i++) {
    if (nxtc[c][0] == -2) fill(c);
    int r = x & 3, bit = (r == 1 || r == 2);
    if (!cnt[c]++) first[c] = passes_done + i;
    int c2 = nxtc[c][bit];
    if (c2 == -1) { halt_at = passes_done + i; halt_ctx = c; halt_r = r; return -1; }
    int d = del[c][r];
    b = 3 * b + ((unsigned __int128)d << i);
    x = (3 * x + d) >> 1; bits--;
    x &= (bits >= 64) ? ~0ULL : ((1ULL << bits) - 1);
    c = c2;
    int l = strlen(ctxs[c]); if (l > maxlen) maxlen = l;
  }
  passes_done += k;
  *B = b;
  return c;
}
static void set_u128(mpz_t z, unsigned __int128 v) {
  mpz_set_ui(z, (unsigned long)(v >> 64)); mpz_mul_2exp(z, z, 64); mpz_add_ui(z, z, (unsigned long)v);
}
static int solve(int c, const mpz_t X, long k, mpz_t B, int needB) {
  if (k <= 40) {
    uint64_t x = mpz_getlimbn(X, 0) & ((1ULL << (k + 1)) - 1);
    unsigned __int128 b;
    int r = leaf(c, x, (int)k, &b);
    if (r >= 0 && needB) set_u128(B, b);
    return r;
  }
  long h = k / 2;
  mpz_t B1, X1, t;
  mpz_init(B1); mpz_init(X1); mpz_init(t);
  mpz_fdiv_r_2exp(X1, X, h + 1);
  int c1 = solve(c, X1, h, B1, 1);
  if (c1 < 0) { mpz_clear(B1); mpz_clear(X1); mpz_clear(t); return -1; }
  mpz_fdiv_r_2exp(X1, X, k + 1);
  pow3(t, h);
  bigmul(X1, X1, t);
  mpz_add(X1, X1, B1);
  mpz_fdiv_q_2exp(X1, X1, h);
  mpz_fdiv_r_2exp(X1, X1, k - h + 1);
  mpz_t B2; mpz_init(B2);
  int c2 = solve(c1, X1, k - h, B2, needB);
  mpz_clear(X1);
  if (c2 >= 0 && needB) {
    pow3(t, k - h);
    bigmul(B, B1, t);
    mpz_mul_2exp(B2, B2, h);
    mpz_add(B, B, B2);
  }
  mpz_clear(B1); mpz_clear(t); mpz_clear(B2);
  return c2;
}

// ---- the file ----
static void xpread(int fd, void *b, size_t n, off_t o) {
  char *p = b; while (n) { ssize_t r = pread(fd, p, n > (1 << 30) ? (1 << 30) : n, o); if (r <= 0) { perror("pread"); exit(3); } p += r; n -= r; o += r; }
}
static void xpwrite(int fd, const void *b, size_t n, off_t o) {
  const char *p = b; while (n) { ssize_t r = pwrite(fd, p, n > (1 << 30) ? (1 << 30) : n, o); if (r <= 0) { perror("pwrite"); exit(3); } p += r; n -= r; o += r; }
}
static void readlow(int fd, long nl, long nlimbs, mpz_t x) {
  if (nlimbs > nl) nlimbs = nl;
  mp_limb_t *p = mpz_limbs_write(x, nlimbs > 0 ? nlimbs : 1);
  if (nlimbs > 0) xpread(fd, p, 8 * nlimbs, 0);
  long n = nlimbs; while (n && !p[n - 1]) n--;
  mpz_limbs_finish(x, n);
}

static long S_LIMBS = 1L << 25;
// X <- ((P X + carry) >> 64 sh) mod 2^Mbits, in place; returns the new length in limbs.  carry is consumed.
// Crash safety: iteration i writes limbs [iS - sh, (i+1)S - sh) and S <= sh/2, so the input from (i-1)S on is still
// intact during iterations i and i+1.  Every second iteration the carry is saved (after the data is synced), and a
// restart redoes at most two iterations.
static void save_ck(long i, long written, const mpz_t carry);
static long CRASHAT = -1;
static long stream(int fd, long nl, const mpz_t P, mpz_t carry, long sh, long Mbits, long i0, long written) {
  long Ml = (Mbits + 63) / 64, S = S_LIMBS;
  if (2 * S > sh) S = sh / 2;
  if (S < 1) { fprintf(stderr, "chunk too short for the streaming pass\n"); exit(1); }
  mpz_t xi, acc; mpz_init(xi); mpz_init(acc);
  mp_limb_t *zero = calloc(S, 8);
  for (long i = i0;; i++) {
    if (i > i0 && i % 2 == 0) { fdatasync(fd); save_ck(i, written, carry); }
    if (CRASHAT >= 0 && i == CRASHAT) { fprintf(stderr, "test crash at iteration %ld\n", i); _exit(9); }
    long start = i * S, o0 = start - sh;
    if (start >= nl && mpz_sgn(carry) == 0) break;
    if (o0 >= Ml) break;
    long len = start < nl ? (nl - start < S ? nl - start : S) : 0;
    if (len) {
      mp_limb_t *p = mpz_limbs_write(xi, len);
      xpread(fd, p, 8 * len, 8 * start);
      long n = len; while (n && !p[n - 1]) n--;
      mpz_limbs_finish(xi, n);
      bigmul(acc, xi, P);
      mpz_add(acc, acc, carry);
    } else mpz_set(acc, carry);
    long as = mpz_size(acc); const mp_limb_t *al = mpz_limbs_read(acc);
    // limbs [0, S) of acc go to positions [o0, o0 + S); negative positions must be zero (exact division)
    for (long q = 0; q < S && o0 + q < 0; q++)
      if (q < as && al[q]) { fprintf(stderr, "ERROR: 3^k X + B not divisible by 2^k (chunk %ld limb %ld)\n", i, q); exit(4); }
    long a = o0 < 0 ? -o0 : 0, e = (o0 + S < Ml) ? S : Ml - o0;
    if (a < e) {
      long e1 = e < as ? e : as;
      if (a < e1) xpwrite(fd, al + a, 8 * (e1 - a), 8 * (o0 + a));
      long z0 = a > e1 ? a : e1;
      if (z0 < e) xpwrite(fd, zero, 8 * (e - z0), 8 * (o0 + z0));
      written = o0 + e;
    }
    mpz_tdiv_q_2exp(carry, acc, 64 * S);
  }
  if (written == Ml && Mbits % 64) {
    mp_limb_t top; xpread(fd, &top, 8, 8 * (Ml - 1));
    top &= (1ULL << (Mbits % 64)) - 1; xpwrite(fd, &top, 8, 8 * (Ml - 1));
  }
  while (written > 0) { mp_limb_t v; xpread(fd, &v, 8, 8 * (written - 1)); if (v) break; written--; }
  if (ftruncate(fd, 8 * written)) { perror("ftruncate"); exit(3); }
  mpz_clear(xi); mpz_clear(acc); free(zero);
  return written;
}

// ---- state ----
static char DIR[4096];
static long long J, KT; static long LG; static long NL; static char CTX[CL];
static int STREAMING;
static char *path(const char *f) { static char b[2][4200]; static int w; w ^= 1; snprintf(b[w], 4200, "%s/%s", DIR, f); return b[w]; }
static void save_meta(const char *phase) {
  FILE *f = fopen(path("meta.tmp"), "w");
  fprintf(f, "%s %lld %s %lld %ld %ld %s\n", phase, J, CTX, KT, LG, NL, MACH);
  fclose(f); rename(path("meta.tmp"), path("meta"));
}
static void save_counts_to(const char *fn) {
  FILE *f = fopen(path("counts.tmp"), "w");
  for (int i = 0; i < nctx; i++) if (cnt[i]) fprintf(f, "%s %llu %lld\n", ctxs[i], cnt[i], first[i]);
  fflush(f); fsync(fileno(f)); fclose(f); rename(path("counts.tmp"), path(fn));
}
static void save_counts(void) { save_counts_to("counts"); }
static void save_ck(long i, long written, const mpz_t carry) {
  FILE *f = fopen(path("carry.tmp"), "w");
  fprintf(f, "%ld %ld\n", i, written); mpz_out_raw(f, carry);
  fflush(f); fsync(fileno(f)); fclose(f); rename(path("carry.tmp"), path("carry"));
}
static void load_ck(long *i, long *written, mpz_t carry) {
  FILE *f = fopen(path("carry"), "r"); if (!f) { perror("carry"); exit(3); }
  if (fscanf(f, "%ld %ld", i, written) != 2 || fgetc(f) != '\n' || !mpz_inp_raw(carry, f)) { fprintf(stderr, "bad carry\n"); exit(3); }
  fclose(f);
}
static void load(void) {
  FILE *f = fopen(path("meta"), "r"); if (!f) { perror("meta"); exit(3); }
  char ph[32], mach[64];
  if (fscanf(f, "%31s %lld %119s %lld %ld %ld %63s", ph, &J, CTX, &KT, &LG, &NL, mach) != 7) { fprintf(stderr, "bad meta\n"); exit(3); }
  fclose(f);
  if (strcmp(ph, "ok") && strcmp(ph, "streaming")) { fprintf(stderr, "bad phase %s\n", ph); exit(3); }
  STREAMING = !strcmp(ph, "streaming");
  MACH = strdup(mach);
  f = fopen(path(STREAMING ? "counts.s" : "counts"), "r");
  if (f) { char s[CL]; unsigned long long n; long long fp; while (fscanf(f, "%119s %llu %lld", s, &n, &fp) == 3) { int c = cid(s); cnt[c] = n; first[c] = fp; } fclose(f); }
}
static void setmach(void) {
  for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
    const char *t = MACH + s * 7 + b * 3;
    if (t[2] == '-') { nx[s][b] = -1; continue; }
    wr[s][b] = t[0] - '0'; mv[s][b] = t[1] == 'R' ? 1 : -1; nx[s][b] = t[2] - 'A';
  }
}
static FILE *LOG;
static void logf_(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
#include <stdarg.h>
static void logf_(const char *fmt, ...) {
  va_list a; va_start(a, fmt); vprintf(fmt, a); va_end(a); fflush(stdout);
  va_start(a, fmt); vfprintf(LOG, fmt, a); va_end(a); fflush(LOG);
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: vstream DIR init KT LOG2L | vstream DIR run [CHUNKS]\n"); return 1; }
  snprintf(DIR, sizeof DIR, "%s", argv[1]);
  flint_set_num_threads(getenv("THREADS") ? atoi(getenv("THREADS")) : 4);
  if (getenv("SLIMBS")) S_LIMBS = atol(getenv("SLIMBS"));
  if (!strcmp(argv[2], "init")) {
    MACH = getenv("MACH") ? getenv("MACH") : "1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---";
    KT = atoll(argv[3]); LG = atol(argv[4]); J = 0;
    snprintf(CTX, CL, "%s", getenv("C0") ? getenv("C0") : "1");
    uint64_t n0 = getenv("N0") ? strtoull(getenv("N0"), 0, 10) : 19;
    int fd = open(path("X.bin"), O_RDWR | O_CREAT | O_TRUNC, 0644);
    xpwrite(fd, &n0, 8, 0); close(fd); NL = 1;
    save_meta("ok"); unlink(path("counts"));
    printf("initialised %s: %s from (%s, %llu), KT %lld, chunks of 2^%ld passes\n", DIR, MACH, CTX, (unsigned long long)n0, KT, LG);
    return 0;
  }
  load(); setmach();
  LOG = fopen(path("log"), "a");
  long chunks = argc > 3 ? atol(argv[3]) : -1;
  int fd = open(path("X.bin"), O_RDWR); if (fd < 0) { perror("X.bin"); return 3; }
  int c = cid(CTX);
  int resuming = STREAMING;
  while (resuming || (chunks-- != 0 && J < KT)) {
    long long k = 1LL << LG; if (J + k > KT) k = KT - J;
    if (k % 64) { fprintf(stderr, "chunk not a multiple of 64\n"); return 1; }
    double t0 = now(), t1;
    mpz_t B, P; mpz_init(B); mpz_init(P);
    int c2; long i0 = 0, w0 = 0;
    if (resuming) {   // finish an interrupted streaming pass; CTX is already c'
      resuming = 0; c2 = c; t1 = t0;
      load_ck(&i0, &w0, B);
      logf_("resuming the streaming pass after pass %lld at iteration %ld\n", J, i0);
    } else {
      mpz_t x; mpz_init(x);
      readlow(fd, NL, (k + 1 + 63) / 64, x);
      passes_done = J;
      c2 = solve(c, x, k, B, 1);
      mpz_clear(x);
      t1 = now();
      if (c2 < 0) {
        logf_("HALT at pass %lld (0-based; the outside repository's Bell %lld) in context %s with n = %d mod 4; %.0f s\n",
              halt_at, halt_at + 2, ctxs[halt_ctx], halt_r, t1 - t0);
        save_counts();
        FILE *f = fopen(path("HALT"), "w"); fprintf(f, "%lld %s %d\n", halt_at, ctxs[halt_ctx], halt_r); fclose(f);
        return 0;
      }
      // what a redo of the streaming pass needs: the counts after the solve, c', and B (as the carry at i = 0)
      save_counts_to("counts.s"); save_ck(0, 0, B);
      char cur[CL]; snprintf(cur, CL, "%s", CTX); snprintf(CTX, CL, "%s", ctxs[c2]);
      save_meta("streaming"); snprintf(CTX, CL, "%s", cur);
    }
    pow3(P, k);
    if (getenv("CRASHAT")) CRASHAT = atol(getenv("CRASHAT"));
    NL = stream(fd, NL, P, B, k / 64, KT - J - k + 1, i0, w0);
    J += k; snprintf(CTX, CL, "%s", ctxs[c2]); c = c2;
    fsync(fd); save_counts(); save_meta("ok");
    int used = 0; for (int i = 0; i < nctx; i++) used += cnt[i] > 0;
    mp_limb_t lo = 0; if (NL) xpread(fd, &lo, 8, 0);
    logf_("pass %lld ctx %s X %ld limbs (%.3g bits) low %016llx contexts %d longest %d; solve %.0f s, stream %.0f s\n",
          J, CTX, NL, 64.0 * NL, (unsigned long long)lo, used, maxlen, t1 - t0, now() - t1);
    mpz_clear(B); mpz_clear(P);
  }
  return 0;
}
