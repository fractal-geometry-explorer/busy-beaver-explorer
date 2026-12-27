// The return rule at stage 1 of the halt chain (README section 7), checked on every word.
//   gcc -O2 -o return_rule return_rule.c && ./return_rule N M      (N cells at most, runs of 1s at most M, of 0s at most 2)
// The head starts in b on the first cell of the word w, just after a turn (its origin), and sweeps right without turning
// to c> 0 1 0 0. The core of the nine machines then leaves 1 1 1 0 0 and turns back. The program follows it until it
// leaves w on the left ("past origin") or comes back, moving right, to the first of the three 1s. There it is in b
// (the 1s are erased), in a (stage 2), or it ended some other way ("other": in c, or at a 0 0 read by c).
#include <stdio.h>
#include <stdlib.h>
enum { B, C, A, F };
static unsigned char w[80];
static int maxrun, shown;
static unsigned long arrive[80], erased[80], stage2[80], past[80], other[80];

static void follow(int n) {
  unsigned char t[90];
  for (int i = 0; i < n; i++) t[i] = w[i];
  t[n] = t[n + 1] = 1; t[n + 2] = t[n + 3] = 0; t[n + 4] = 2;
  for (int o = 0; o < n; o++) t[o] = 1 - t[o];            // the sweep that arrived flipped every cell
  arrive[n]++;
  int o = n - 1, s = F, right = 0;
  for (long k = 0; k < 100000; k++) {
    if (o < 0) { past[n]++; return; }
    if (right && o == n - 1) {
      if (s == B) erased[n]++;
      else if (s == A) {
        stage2[n]++;
        if (shown < 6) { shown++; printf("stage 2: n=%d ", n); for (int i = 0; i < n; i++) putchar('0' + w[i]); puts(""); }
      } else other[n]++;
      return;
    }
    int x = t[o];
    if (s == F) { right = 0; if (x) o--; else { t[o] = 1; o--; s = A; } }
    else if (s == A) { if (x) { t[o] = 0; o--; s = F; right = 0; } else { t[o] = 1; o++; s = B; right = 1; } }
    else if (s == B) { t[o] = 1 - x; o++; if (!x) s = C; right = 1; }
    else if (x) { t[o] = 0; o++; s = A; right = 1; }
    else if (t[o + 1] == 1) { t[o] = 1; o--; s = F; right = 0; }     // c> 0 1 -> <f 1 1
    else { other[n]++; return; }
  }
  other[n]++;
}

static void words(int n, int s, int run, int N) {           // all words the head crosses without turning
  if (s == C && n > 0 && w[n - 1] == 0) follow(n);
  if (n == N) return;
  for (int x = 0; x < 2; x++) {
    if ((s == C && !x) || (s == A && x)) continue;
    int r = n && w[n - 1] == x ? run + 1 : 1;
    if (r > (x ? maxrun : 2)) continue;
    w[n] = x;
    words(n + 1, s == B ? (x ? B : C) : s == C ? A : B, r, N);
  }
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: return_rule N M\n"); return 2; }
  int N = atoi(argv[1]); maxrun = atoi(argv[2]);
  if (N < 1 || N > 70) { fprintf(stderr, "N must be 1 to 70\n"); return 2; }
  words(0, B, 0, N);
  unsigned long T[5] = {0};
  for (int n = 1; n <= N; n++) { T[0] += arrive[n]; T[1] += past[n]; T[2] += erased[n]; T[3] += stage2[n]; T[4] += other[n]; }
  printf("words up to %d cells, runs of 1s up to %d: arrive %lu, past origin %lu, erased %lu, stage 2 %lu, other %lu\n", N, maxrun, T[0], T[1], T[2], T[3], T[4]);
}
