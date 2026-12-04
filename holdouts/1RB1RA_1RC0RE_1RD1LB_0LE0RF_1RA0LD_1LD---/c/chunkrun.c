/* chunkrun: exact simulation of a 6-state 2-symbol machine from blank tape with 16-cell chunks and memoised
   chunk transitions (state, entry side, chunk content) -> (content, exit side, state, steps).  Exact: the same
   steps as the plain machine; each chunk transition is computed once by single steps and reused.  About 1.5e9
   machine steps a second on the sweeping machines of the stack family "halving" (10x tools/c/tmrun.c).

   usage: chunkrun MACHINE MAX_STEPS [report_every_steps] [MAX_SECONDS]
   prints progress lines and finally "running STEPS ones .. width_cells .. tapehash H" or "halted STEPS ...".
   PLAIN=1 chunkrun ...   the same with single steps only (reference); both print the same tapehash (FNV-1a over
                          the 16-bit chunks between the outermost nonzero chunks) after the same number of steps.
   LR_CKPT=dir            checkpoint/resume in dir (longrun contract: state.bin by rename every 240 s (CKSEC),
                          PROGRESS, RESULT at the end; exit 0 when MAX_STEPS is reached)
   LR_CKPT=dir chunkrun --verify   checks the checkpoint (stored hash of the tape) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#define NC (1u<<23)               /* chunks: 134M cells */
static uint16_t tape[NC];
typedef struct { uint16_t c; uint8_t ok, side, st, halt; uint16_t pos; uint32_t steps; } ent;  /* side: 0 exit left, 1 exit right */
static ent *tab;
static int wr[6][2], mv[6][2], nx[6][2];

static void fill(ent *e, int s, int side, uint16_t c) {
  int p = side ? 15 : 0; uint32_t k = 0;
  for (;;) {
    int r = (c >> p) & 1;
    if (nx[s][r] < 0) { e->halt = 1; e->c = c; e->st = s; e->pos = p; e->steps = k; break; }
    if (wr[s][r]) c |= (1u << p); else c &= ~(1u << p);
    p += mv[s][r]; s = nx[s][r]; k++;
    if (p < 0) { e->side = 0; break; }
    if (p > 15) { e->side = 1; break; }
    if (k > 2000000) { fprintf(stderr, "chunk loop\n"); exit(5); }
  }
  e->c = c; e->st = s; e->steps = k; e->ok = 1;
}

static const char *ck = NULL;
typedef struct { uint64_t steps, max; long ci, lo, hi; int s, side; char m[48]; uint64_t hash; } hdr_t;
static uint64_t thash(long lo, long hi) { uint64_t h = 1469598103934665603ULL; for (long j = lo; j <= hi; j++) { h ^= tape[j]; h *= 1099511628211ULL; } return h; }
static void save(hdr_t *h) {
  char fn[4096], tmp[4096];
  snprintf(fn, sizeof fn, "%s/state.bin", ck); snprintf(tmp, sizeof tmp, "%s/state.bin.tmp", ck);
  h->hash = thash(h->lo, h->hi);
  FILE *f = fopen(tmp, "wb"); if (!f) { perror("ckpt"); exit(2); }
  fwrite(h, sizeof *h, 1, f); fwrite(tape + h->lo, 2, h->hi - h->lo + 1, f); fclose(f); rename(tmp, fn);
  snprintf(fn, sizeof fn, "%s/PROGRESS", ck); snprintf(tmp, sizeof tmp, "%s/PROGRESS.tmp", ck);
  f = fopen(tmp, "w"); fprintf(f, "steps=%llu width_cells=%ld\n", (unsigned long long)h->steps, (h->hi - h->lo + 1) * 16); fclose(f); rename(tmp, fn);
}
static int load(hdr_t *h) {
  char fn[4096]; snprintf(fn, sizeof fn, "%s/state.bin", ck);
  FILE *f = fopen(fn, "rb"); if (!f) return 0;
  if (fread(h, sizeof *h, 1, f) != 1) { fprintf(stderr, "bad ckpt\n"); exit(2); }
  if (fread(tape + h->lo, 2, h->hi - h->lo + 1, f) != (size_t)(h->hi - h->lo + 1)) { fprintf(stderr, "bad ckpt\n"); exit(2); }
  fclose(f);
  if (thash(h->lo, h->hi) != h->hash || h->ci < h->lo - 1 || h->ci > h->hi + 1 || h->s < 0 || h->s > 5) { fprintf(stderr, "checkpoint fails its check\n"); exit(2); }
  return 1;
}

int main(int argc, char **argv) {
  ck = getenv("LR_CKPT");
  if (argc > 1 && !strcmp(argv[1], "--verify")) { hdr_t h; if (!ck) return 2; if (!load(&h)) { printf("no checkpoint\n"); return 0; } printf("ok %s steps %llu\n", h.m, (unsigned long long)h.steps); return 0; }
  int plain = getenv("PLAIN") != NULL;
  const char *m = argv[1];
  double maxsteps = atof(argv[2]);
  uint64_t MAX = (uint64_t)maxsteps;
  uint64_t rep = argc > 3 ? (uint64_t)atof(argv[3]) : 0;
  double maxsec = argc > 4 ? atof(argv[4]) : 1e18;
  for (int s = 0; s < 6; s++) for (int r = 0; r < 2; r++) {
    const char *x = m + 7 * s + 3 * r;
    if (x[2] == '-') { nx[s][r] = -1; continue; }
    wr[s][r] = x[0] - '0'; mv[s][r] = x[1] == 'R' ? 1 : -1; nx[s][r] = x[2] - 'A';
  }
  tab = calloc((size_t)6 * 2 * 65536, sizeof(ent));
  /* head at cell 0 of chunk NC/2, state A: run single steps until the head leaves its chunk */
  uint64_t steps = 0; long ci = NC / 2, lo = ci, hi = ci; int s = 0, p = 0;
  uint64_t nextrep = rep ? rep : ~0ULL;
  time_t t0 = time(NULL);
  /* first: single steps in the start chunk */
  for (;;) {
    uint16_t c = tape[ci]; int r = (c >> p) & 1;
    if (nx[s][r] < 0) { printf("halted %llu\n", (unsigned long long)(steps + 1)); return 3; }
    if (wr[s][r]) c |= 1u << p; else c &= ~(1u << p);
    tape[ci] = c; p += mv[s][r]; s = nx[s][r]; steps++;
    if (p < 0 || p > 15) break;
  }
  int side = p < 0 ? 1 : 0;           /* entry side of the next chunk: came from its right if we moved left */
  ci += p < 0 ? -1 : 1;
  hdr_t H; time_t lastck = time(NULL); uint64_t iter = 0;
  if (ck && load(&H)) {
    if (strncmp(H.m, m, 47)) { fprintf(stderr, "ckpt of another machine\n"); return 2; }
    steps = H.steps; ci = H.ci; lo = H.lo; hi = H.hi; s = H.s; side = H.side;
    fprintf(stderr, "resumed at %llu\n", (unsigned long long)steps);
    nextrep = rep ? (steps / rep + 1) * rep : ~0ULL;
  }
  /* main loop: head enters chunk ci at its left end (side 0) or right end (side 1) in state s */
  while (steps < MAX) {
    if (ci < 2 || ci > (long)NC - 3) { fprintf(stderr, "tape full\n"); return 4; }
    if (ci < lo) lo = ci; if (ci > hi) hi = ci;
    uint16_t c = tape[ci];
    if (plain) { /* reference: single steps only */
      int pp = side ? 15 : 0;
      while (pp >= 0 && pp <= 15 && steps < MAX) { int r = (c >> pp) & 1; if (nx[s][r] < 0) { printf("halted %llu\n", (unsigned long long)(steps + 1)); return 3; }
        if (wr[s][r]) c |= 1u << pp; else c &= ~(1u << pp); pp += mv[s][r]; s = nx[s][r]; steps++; }
      tape[ci] = c; if (pp > 15) { ci++; side = 0; } else if (pp < 0) { ci--; side = 1; } continue;
    }
    ent *e = &tab[((size_t)(s * 2 + side) << 16) | c];
    if (!e->ok) fill(e, s, side, c);
    if (e->halt) {
      printf("halted %llu (chunk %ld pos %d state %c)\n", (unsigned long long)(steps + e->steps + 1), ci - NC / 2, e->pos, 'A' + e->st);
      return 3;
    }
    if (steps + e->steps > MAX) {     /* finish with single steps */
      int pp = side ? 15 : 0;
      while (steps < MAX) {
        int r = (c >> pp) & 1;
        if (wr[s][r]) c |= 1u << pp; else c &= ~(1u << pp);
        pp += mv[s][r]; s = nx[s][r]; steps++;
      }
      tape[ci] = c; p = pp; break;
    }
    tape[ci] = e->c; steps += e->steps; s = e->st;
    if (e->side) { ci++; side = 0; } else { ci--; side = 1; }
    if (ck && ((++iter & 0xffffff) == 0) && difftime(time(NULL), lastck) > (getenv("CKSEC") ? atof(getenv("CKSEC")) : 240)) {
      memset(&H, 0, sizeof H); H.steps = steps; H.max = MAX; H.ci = ci; H.lo = lo; H.hi = hi; H.s = s; H.side = side; strncpy(H.m, m, 47);
      save(&H); lastck = time(NULL);
    }
    if (steps >= nextrep) {
      long ones = 0; for (long j = lo; j <= hi; j++) ones += __builtin_popcount(tape[j]);
      printf("steps %llu width_cells %ld ones %ld elapsed %lds\n", (unsigned long long)steps, (hi - lo + 1) * 16, ones, (long)(time(NULL) - t0));
      fflush(stdout); nextrep += rep;
      if (difftime(time(NULL), t0) > maxsec) break;
    }
  }
  long ones = 0; uint64_t h = 1469598103934665603ULL;
  /* hash cells lo..hi chunks, trimmed of zero chunks at both ends */
  long a = lo, b = hi; while (a < b && !tape[a]) a++; while (b > a && !tape[b]) b--;
  for (long j = lo; j <= hi; j++) ones += __builtin_popcount(tape[j]);
  for (long j = a; j <= b; j++) { h ^= tape[j]; h *= 1099511628211ULL; }
  printf("running %llu ones %ld width_cells %ld tapehash %016llx\n", (unsigned long long)steps, ones, (hi - lo + 1) * 16, (unsigned long long)h);
  if (ck) {
    char fn[4096]; snprintf(fn, sizeof fn, "%s/RESULT", ck); FILE *f = fopen(fn, "w");
    fprintf(f, "%s running %llu ones %ld width_cells %ld tapehash %016llx\n", m, (unsigned long long)steps, ones, (hi - lo + 1) * 16, (unsigned long long)h); fclose(f);
    memset(&H, 0, sizeof H); H.steps = steps; H.max = MAX; H.ci = ci; H.lo = lo; H.hi = hi; H.s = s; H.side = side; strncpy(H.m, m, 47); save(&H);
  }
  return 0;
}
