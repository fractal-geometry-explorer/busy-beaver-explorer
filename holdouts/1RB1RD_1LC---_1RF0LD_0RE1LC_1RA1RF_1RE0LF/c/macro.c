/* Token-level macro simulator of 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF (the model of py/macro.py).
 *   ./macro run T        run the macro model to T machine steps, print counts, growth records and rare events
 *   ./macro check T K    run the direct simulator alongside up to T steps: at every left-sweep event the step count
 *                        must agree; every K events the whole tape is compared cell by cell
 * Tape model: 0^inf L[0] 0 L[1] 0 ... L[nl-1] 0 1^cb <head> R ; R = zero runs between 1s (stack, top = R[nr-1]).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll;
#define INF ((ll)1 << 60)
#define CAPS (1 << 22)
static ll Ls[CAPS], Rs[CAPS]; static int nl = 0, nr = 0;
static ll t = 2, n = 1, events = 0;
static ll cnt[16]; /* 0 LS1 1 LSodd 2 LSeven 3 Fs>=4 4 FE 5 D1 6 Es>=3 7 Ds-close 8 Es1 9 Ds z>=2 */
static int halted = 0; static const char *hwhy = "";
static ll rare_print = 0;
static inline ll popL(void) { return nl ? Ls[--nl] : 0; }
static inline void pushL(ll v) { Ls[nl++] = v; }
static inline ll popR(void) { return nr > 1 ? Rs[--nr] : INF; }   /* bottom INF never removed */
static inline void pushR(ll v) { if (v >= INF / 2) { if (nr == 0 || Rs[nr - 1] < INF / 2) Rs[nr++] = INF; } else Rs[nr++] = v; }
static void ds(ll cb);
static void es(ll r, ll cb) {
  if (r == 1) { t += 2; ds(cb + 2); return; }
  if (r == 2) { t += 2; halted = 1; hwhy = "Es2"; return; }
  t += 3; pushR(r >= INF / 2 ? INF : r - 3); n = cb + 2; cnt[6]++;
}
static void fs(ll cb) {
  for (;;) {
    ll z = popR();
    if (z == 1) { t += 2; cb += 2; continue; }
    if (z == 2) { t += 3; ds(cb + 3); return; }
    if (z == 3) { t += 3; halted = 1; hwhy = "Fs3"; return; }
    if (z >= 4) { t += 4; pushR(z >= INF / 2 ? INF : z - 4); n = cb + 3; cnt[3]++; return; }
    /* z == 0: F erases back */
    cnt[4]++;
    t += cb + 2;
    { ll b = popL(); ll zn = popR(); ll r = zn >= INF / 2 ? INF : cb + 1 + zn;
      if (rare_print) { int j = 0, i = nr - 1; while (i >= 1 && Rs[i] == 1) { j++; i--; }
        ll after = Rs[i] >= INF / 2 ? -1 : Rs[i];
        fprintf(stderr, "FE t=%lld cb=%lld znext=%lld r=%lld ones_after=%d run_after=%lld\n", t, cb, zn >= INF / 2 ? -1 : zn, r >= INF / 2 ? -1 : r, j + (zn == 1), after); }
      es(r, b + 1); }
    return;
  }
}
static void ds(ll cb) {
  ll z = popR();
  if (z == 0) { t += 1; n = cb; cnt[5]++; return; }
  pushL(cb); cnt[7]++;
  if (z == 1) { t += 2; fs(1); return; }
  t += 1; cnt[9]++;
  if (rare_print) fprintf(stderr, "Ds t=%lld z=%lld cb=%lld\n", t, z >= INF / 2 ? -1 : z, cb);
  es(z >= INF / 2 ? INF : z - 1, 0);
}
static void run_ls(void) {
  events++;
  if (n & 1) {
    t += 2 * n + 2;
    if (n == 1) { cnt[0]++; ds(2); return; }
    cnt[1]++; pushL(2); fs(n - 2); return;
  }
  cnt[2]++;
  { ll a = popL(), b = popL(); ll i;
    t += n + a + 4 + 3;
    for (i = 0; i < n / 2 - 1; i++) Rs[nr++] = 1;
    Rs[nr++] = a; n = b + 3; }
}
/* tape string of the model, as in macro.py tape(): from leftmost 1 to last 1; returns length, head index */
static int mtape(char *buf, int *head) {
  int k = 0, i; ll j;
  for (i = 0; i < nl; i++) { for (j = 0; j < Ls[i]; j++) buf[k++] = 1; buf[k++] = 0; }
  for (j = 0; j < n; j++) buf[k++] = 1;
  *head = k - 1; buf[k++] = 1;
  for (i = nr - 1; i >= 1; i--) { for (j = 0; j < Rs[i]; j++) buf[k++] = 0; buf[k++] = 1; }
  { int s = 0; while (s < k && !buf[s]) s++; int e = k; while (e > s && !buf[e - 1]) e--;
    memmove(buf, buf + s, e - s); *head -= s; return e - s; }
}
#define NT (1 << 20)
static unsigned char tape[NT]; static char mb[NT];
int main(int argc, char **argv) {
  Rs[nr++] = INF;
  if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
  ll T = atoll(argv[2]);
  if (!strcmp(argv[1], "run")) {
    rare_print = argc > 3;
    ll width_rec = 0, next_rep = 1000000;
    while (t < T && !halted) {
      run_ls();
      if (t >= next_rep) {
        ll w = 0; for (int i = 0; i < nl; i++) w += Ls[i] + 1; w += n + 1;
        for (int i = nr - 1; i >= 1; i--) w += Rs[i] + 1; printf("t>=%lld: t=%lld events=%lld width=%lld nl=%d nr=%d\n", next_rep, t, events, w, nl, nr); fflush(stdout); next_rep *= 10; }
      (void)width_rec;
    }
    if (halted) printf("HALT %s at t=%lld\n", hwhy, t);
    printf("t=%lld events=%lld LS1=%lld LSodd=%lld LSeven=%lld Fs4=%lld FE=%lld D1=%lld Es3=%lld Dsclose=%lld Dsz2=%lld\n",
           t, events, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], cnt[5], cnt[6], cnt[7], cnt[9]);
    return 0;
  }
  /* check mode: direct simulation in lockstep */
  ll K = atoll(argv[3]);
  static const int W[6][2] = {{1,1},{1,0},{1,0},{0,1},{1,1},{1,0}};
  static const int Dd[6][2] = {{1,1},{-1,0},{1,-1},{1,-1},{1,1},{1,-1}};
  static const int NS[6][2] = {{1,3},{2,-1},{5,3},{4,2},{0,5},{4,5}};
  int p = NT / 2, s = 0, prev = -1, pprev = -1; ll tt = 0, ev = 0, full = 0; int lo = p, hi = p;
  while (tt < T) {
    int c = tape[p]; int ns = NS[s][c];
    if (ns < 0) { printf("direct HALT at %lld\n", tt); return 1; }
    tape[p] = W[s][c]; p += Dd[s][c]; pprev = prev; prev = s; s = ns; tt++;
    if (p < lo) lo = p; if (p > hi) hi = p;
    if (s == 2 && (prev == 1 || (prev == 3 && pprev == 0))) {
      if (t != tt) { printf("MISMATCH step: macro %lld direct %lld (event %lld)\n", t, tt, ev); return 1; }
      ev++;
      if (ev % K == 0) {
        int a = lo, b = hi; while (!tape[a]) a++; while (!tape[b]) b--;
        int head, len = mtape(mb, &head);
        if (len != b - a + 1 || head != p - a || memcmp(mb, tape + a, len)) { printf("MISMATCH tape at t=%lld\n", tt); return 1; }
        full++;
      }
      run_ls();
      if (halted) { printf("macro halts?? %s\n", hwhy); return 1; }
    }
  }
  printf("agree: %lld events (step counts), %lld full tape comparisons, up to step %lld\n", ev, full, tt);
  return 0;
}
