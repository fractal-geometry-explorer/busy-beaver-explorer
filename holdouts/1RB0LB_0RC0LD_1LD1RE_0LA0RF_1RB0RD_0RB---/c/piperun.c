// piperun.c: the word pass of c/deficit.c (deficit form, lean/Deficit.lean) with several rounds in flight at once.
//
// A round only moves right and only touches the 5 cells at its position, and round r+1 starts 2 cells left of
// round r.  So round r+1 can run behind round r as long as it stays at least 8 cells behind it: THREADS threads
// take rounds in turn, each waiting on the position of the round before.  The rounds, and so the words, are exactly
// those of c/deficit.c and c/wordrun.c (check with DUMP: the files must be equal).
//
// usage: gcc -O2 -pthread -o piperun piperun.c && ./piperun THREADS ROUNDS [EVERY [DUMP [START R0]]]
//   START R0: go on from START, a DUMP of the word after R0 rounds
// stdout: JUNK (the pass ends on a 0 with a 1 right after it), 1011, 111 (with HALT for 1111 and STOP for 11100,
//   which has no proved rule), positions counted from the front of the word of that round, with the cells from
//   4 before the position to 24 after it (further left the rounds behind may already have changed them).  For a
//   JUNK line, shown cells 2 to 4 are the digit block the round wrote just before the junk: 100 means it took 3
//   visits, the dangerous case (see README); 000 means 2 visits, safe.
// Junk window (lean/JunkShapes.lean): for each round r, the tail of round r-1 after its last doubler token D and its
//   first B, j = tokens after that B, and c = the count that round r's block reading that B as a doubler sends on.
//   Junk iff 2^j <= c < 2^(j+1), dangerous iff also c != 2^j.  NEAR lines for j >= 1 and c at most 2 (j = 1) or 4
//   (j >= 2) above the window; at the end HIST j c count (j < 8, c < 64) and MISC counters (noB: no B after the last
//   D; notD: that B not read as a doubler; big: count or tail beyond the recorded range, level >= 24).
// PIPE_MODE_A=1: the rules of 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD--- (1011 -> 1000 with one visit; every 111 halts),
//   lean/Word.lean and lean/Deficit.lean of that machine.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>
#include <pthread.h>
static uint8_t *T; static const long N = 1L << 30; static long F0;
static long R, every, NT, R0; static int MODE_A;  // MODE_A: 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD--- (1011 -> 1000, every 111 halts)
#define SLOTS 64
typedef struct { long pos; long n; char ty; } Tok;   // a block of the round: start, count there (-1 if >= 2^40), A/B/D
#define RING 64
static Tok ring[SLOTS][RING]; static int rlen[SLOTS]; static int rskip[SLOTS];   // rskip: a block left out (level >= 24) after the last recorded D
static long hist[8][64];       // hist[j][c]: rounds whose last doubler (reading the round before's first B after its last D) sent c
static long nmiss_notD, nmiss_big, nnoB;
// only blocks at level < 24 are recorded (the word end); a block left out after the last recorded D sets skip
static inline void tok_(Tok *rg, int *rl, int *skip, long pos, long e, long c, char ty) {
  if (e >= 24) { *skip = 1; return; }
  if (ty == 'D') *skip = 0;
  Tok *t = &rg[*rl % RING]; t->pos = pos; t->n = (1L << e) - c; t->ty = ty; (*rl)++;
}
#define tok(S_, P_, E_, C_, T_) do { if (__builtin_expect((E_) >= 24, 1)) skip = 1; else { if ((T_) == 'D') skip = 0; Tok *t_ = &ring[S_][rl % RING]; t_->pos = P_; t_->n = (1L << (E_)) - (C_); t_->ty = T_; rl++; } } while (0)
static long prog[SLOTS];     // position of round r in slot r % SLOTS (LONG_MAX when done)
static long tag[SLOTS];      // which round the slot holds
static long Emax, stopr = LONG_MAX, njunk, n1011;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static void show(long a, long b) { putchar('|'); for (long i = a; i < b; i++) putchar('0' + T[i]); putchar('|'); }
static void event(const char *what, long r, long p, long F, long e, long c) {
  if (r > __atomic_load_n(&stopr, __ATOMIC_ACQUIRE)) return;   // a round behind a stopped one
  pthread_mutex_lock(&mu);
  printf("%s round %ld at %ld from the front, level %ld deficit %ld ", what, r, p - F, e, c);
  show(p - 4, p + 24); printf("\n"); fflush(stdout);   // cells left of p - 4 may already hold later rounds
  pthread_mutex_unlock(&mu);
}
static void *worker(void *arg) {
  long t = (long)arg;
  for (long r = R0 + t + 1; r <= R; r += NT) {
    long s = r % SLOTS;
    // wait until round r - 1 has started
    while (__atomic_load_n(&tag[s], __ATOMIC_ACQUIRE) != r) ;
    long ps = (r - 1) % SLOTS;
    long F = F0 - 2 * r;
    if (__atomic_load_n(&stopr, __ATOMIC_ACQUIRE) < r) { __atomic_store_n(&prog[s], LONG_MAX, __ATOMIC_RELEASE); break; }
    T[F] = 1; T[F + 1] = 0;
    __atomic_store_n(&prog[s], F, __ATOMIC_RELEASE);
    {  // round r + 1 may start now, behind this one (its slot's earlier round, r + 1 - SLOTS, is long done)
      long n = (r + 1) % SLOTS;
      __atomic_store_n(&prog[n], LONG_MIN, __ATOMIC_RELAXED);
      __atomic_store_n(&tag[n], r + 1, __ATOMIC_RELEASE);
    }
    int rl = 0, skip = 0;
    long p = F, e = 0, c = 0, q = r == R0 + 1 ? LONG_MAX : __atomic_load_n(&prog[ps], __ATOMIC_ACQUIRE);
    for (;;) {
      if (e < 62 && c == (1L << e)) break;
      while (q < p + 8) q = __atomic_load_n(&prog[ps], __ATOMIC_ACQUIRE);
      uint8_t *w = T + p;
      if (w[0] == 0) {
        w[0] = 1; c++;
        if (e < 62 && c == (1L << e) && w[1] == 1) { __atomic_add_fetch(&njunk, 1, __ATOMIC_RELAXED); event("JUNK", r, p, F, e, c - 1); }
        continue;
      }
      if (w[2] == 0) { w[0] = e == 0 ? 0 : !(c & 1); w[1] = 0; tok(s, p, e, c, w[0] ? 'B' : 'A'); if (e > 0) { e--; c /= 2; } p += 3; }
      else if (w[1] == 0 && w[3] == 0) { tok(s, p, e, c, 'D'); e++; c *= 2; p += 4; }
      else if (w[1] == 0) {
        __atomic_add_fetch(&n1011, 1, __ATOMIC_RELAXED); event("1011", r, p, F, e, c);
        if (MODE_A) { w[0] = 1; w[1] = 0; w[2] = 0; w[3] = 0; c++; continue; }   // vis_1011 of the 1LD machine: one visit, no carry
        w[0] = 0; w[2] = 0; w[3] = 1; c++;
        if (e < 62 && c == (1L << e) && w[4] == 1) { __atomic_add_fetch(&njunk, 1, __ATOMIC_RELAXED); event("JUNK(after 1011)", r, p + 3, F, e, c - 1); }
      } else {
        event("111", r, p, F, e, c);
        pthread_mutex_lock(&mu);
        if (MODE_A) printf("HALT round %ld (111, vis_111_halts)\n", r); else
        if (w[3] == 1) printf("HALT round %ld (1111)\n", r); else if (w[4] == 0) printf("STOP round %ld: 11100 has no proved rule\n", r);
        pthread_mutex_unlock(&mu);
        if (MODE_A || w[3] == 1 || w[4] == 0) { __atomic_store_n(&stopr, r, __ATOMIC_RELEASE); break; }
        w[1] = 0; c++;
      }
      if (c > (1L << 40)) { fprintf(stderr, "deficit too large\n"); exit(1); }
      if (p + 8 >= N) { fprintf(stderr, "tape overflow\n"); exit(1); }
      __atomic_store_n(&prog[s], p, __ATOMIC_RELEASE);
    }
    rskip[s] = skip; __atomic_store_n(&rlen[s], rl, __ATOMIC_RELEASE);
    if (r > R0 + 1 && __atomic_load_n(&stopr, __ATOMIC_ACQUIRE) > r) {   // the junk window of round r, read off round r-1's tail
      while (__atomic_load_n(&prog[ps], __ATOMIC_ACQUIRE) != LONG_MAX) ;
      int L = rlen[ps] < RING ? rlen[ps] : RING, iD = -1, iB = -1, k;
      for (k = 1; k <= L; k++) { Tok *t = &ring[ps][(rlen[ps] - k) % RING]; if (t->ty == 'D') { iD = k; break; } }
      if (iD > 0) for (k = iD - 1; k >= 1; k--) { Tok *t = &ring[ps][(rlen[ps] - k) % RING]; if (t->ty == 'B') { iB = k; break; } }
      if (iD < 0 || rskip[ps]) { __atomic_add_fetch(&nmiss_big, 1, __ATOMIC_RELAXED); }
      else if (iB < 0) { __atomic_add_fetch(&nnoB, 1, __ATOMIC_RELAXED); }
      else {
        int j = iB - 1; long bpos = ring[ps][(rlen[ps] - iB) % RING].pos, cc = -2; char ty = '?';
        int L2 = rlen[s] < RING ? rlen[s] : RING;
        for (k = 1; k <= L2; k++) { Tok *t = &ring[s][(rlen[s] - k) % RING]; long d = bpos - t->pos; if (d == 1 || d == 2) { ty = t->ty; cc = t->n < 0 ? -1 : 2 * t->n; break; } if (d > 2) break; }
        if (ty != 'D') __atomic_add_fetch(&nmiss_notD, 1, __ATOMIC_RELAXED);
        else if (cc < 0) __atomic_add_fetch(&nmiss_big, 1, __ATOMIC_RELAXED);
        else {
          if (j < 8 && cc < 64) __atomic_add_fetch(&hist[j][cc], 1, __ATOMIC_RELAXED);
          long lo = 1L << j, hi = (1L << (j + 1)) - 1;
          if (j >= 1 && j < 40 && cc <= hi + 2 + (j >= 2 ? 2 : 0)) {
            pthread_mutex_lock(&mu);
            printf("NEAR round %ld j %d c %ld window %ld..%ld %s\n", r, j, cc, lo, hi, cc < lo ? "below" : cc == lo ? "junk-safe" : cc <= hi ? "junk-DANGEROUS" : "above");
            pthread_mutex_unlock(&mu);
          }
        }
      }
    }
    pthread_mutex_lock(&mu); if (p + 4 > Emax) Emax = p + 4; pthread_mutex_unlock(&mu);
    __atomic_store_n(&prog[s], LONG_MAX, __ATOMIC_RELEASE);
    if (r % every == 0) { pthread_mutex_lock(&mu); fprintf(stderr, "round %ld junk %ld 1011 %ld\n", r, njunk, n1011); pthread_mutex_unlock(&mu); }
    if (__atomic_load_n(&stopr, __ATOMIC_ACQUIRE) <= r) break;
  }
  return NULL;
}
int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  if (argc < 3) { fprintf(stderr, "usage: %s THREADS ROUNDS [EVERY [DUMP]]\n", argv[0]); return 2; }
  if (getenv("PIPE_MODE_A")) MODE_A = 1;
  NT = atol(argv[1]); R = atol(argv[2]); every = argc > 3 ? atol(argv[3]) : 10000;
  T = calloc(N, 1); F0 = N / 4; T[F0] = 1; Emax = F0 + 1;   // after 0 rounds the word is 1
  if (argc > 6) {  // resume: START is a DUMP of the word after R0 rounds
    R0 = atol(argv[6]); F0 = N / 4 + 2 * R0; T[F0] = 0;
    FILE *f = fopen(argv[5], "r"); if (!f) { perror(argv[5]); return 1; }
    long i = F0 - 2 * R0; int ch; while ((ch = fgetc(f)) == '0' || ch == '1') T[i++] = ch - '0';
    fclose(f); Emax = i;
  }
  tag[(R0 + 1) % SLOTS] = R0 + 1; prog[(R0 + 1) % SLOTS] = LONG_MIN;
  pthread_t th[64];
  for (long t = 0; t < NT; t++) pthread_create(&th[t], NULL, worker, (void *)t);
  for (long t = 0; t < NT; t++) pthread_join(th[t], NULL);
  long last = stopr < R ? stopr : R, F = F0 - 2 * last, E = Emax;
  while (E > F && T[E - 1] == 0) E--;
  for (int j = 0; j < 8; j++) for (int c = 0; c < 64; c++) if (hist[j][c]) printf("HIST %d %d %ld\n", j, c, hist[j][c]);
  printf("MISC noB %ld notD %ld big %ld\n", nnoB, nmiss_notD, nmiss_big);
  printf("DONE %ld rounds, length %ld, junk %ld, 1011 %ld\n", last, E - F, njunk, n1011);
  if (argc > 4) { FILE *f = fopen(argv[4], "w"); for (long i = F; i < E; i++) fputc('0' + T[i], f); fputc('\n', f); fclose(f); }
  return 0;
}
