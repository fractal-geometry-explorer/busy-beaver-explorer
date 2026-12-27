// Turns at the right end of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB from real arrivals with made-up pieces behind
// them (27 December 2026).  Each line of arrivals.txt (c/arrivals.c) is a real arrival: the end 1^a 00 (10)^j 1, the
// state, and the last 16 finished pieces.  Keep the last M of them, put 30 made-up pieces in front, run the machine
// until the head is back left of the 22nd piece from the left (the turn is over and the leftward sweep goes on) or
// halts, TRIALS times per arrival.  The made-up pieces (a, k): a even 2..20, k 1..12, uniformly, and
//   MODE 0  any;  MODE 1  no (a, 1) other than (4, 1);  MODE 2  as 1, but (2, 1) and (8, 1) allowed;
//   MODE 3  as 1, but (2, 1) allowed;  MODE 4  drawn from the pieces of all arrivals (the run's own mix).
// Prints each halt (the arrival, the piece it happens in, the pieces next to the end) and the totals.
// usage: gcc -O2 -o turnmix turnmix.c && ./turnmix MODE M TRIALS SEED < arrivals.txt
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 30000
#define MAXA 20000
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static unsigned char t[N];
static char ST[MAXA];
static int AA[MAXA], JJ[MAXA], PA[MAXA][16], PK[MAXA][16], NA;
static int put(int p, int a, int k) {
  for (int x = 0; x < a; x++) t[p++] = 1;
  p += 2;
  for (int x = 0; x < k; x++) { t[p] = 1; p += 2; }
  return p;
}
static void made_up(int mode, int *a, int *k) {
  if (mode == 4) { int r = rand() % NA, q = rand() % 16; *a = PA[r][q]; *k = PK[r][q]; return; }
  for (;;) {
    *a = 2 * (1 + rand() % 10); *k = 1 + rand() % 12;
    if (mode == 0 || *k != 1 || *a == 4) return;
    if (mode == 2 && (*a == 2 || *a == 8)) return;
    if (mode == 3 && *a == 2) return;
  }
}
int main(int argc, char **argv) {
  if (argc < 5) return 1;
  int mode = atoi(argv[1]), M = atoi(argv[2]);
  long T = atol(argv[3]);
  srand(atoi(argv[4]));
  while (NA < MAXA && scanf(" %c %d %d", &ST[NA], &AA[NA], &JJ[NA]) == 3) {
    for (int q = 0; q < 16; q++)
      if (scanf("%d %d", &PA[NA][q], &PK[NA][q]) != 2) return 1;
    NA++;
  }
  long runs = 0, halts = 0, arrh = 0;
  for (int x = 0; x < NA; x++) {
    long h = 0;
    for (long q = 0; q < T; q++) {
      memset(t, 0, N);
      int p = 200, bound = 0, A[64], K[64], P[64], n = 0;
      for (int i = 0; i < 30; i++) {
        if (i == 8) bound = p;
        made_up(mode, &A[n], &K[n]);
        P[n] = p; p = put(p, A[n], K[n]); n++;
      }
      for (int i = 16 - M; i < 16; i++) { A[n] = PA[x][i]; K[n] = PK[x][i]; P[n] = p; p = put(p, A[n], K[n]); n++; }
      P[n] = p;
      for (int y = 0; y < AA[x]; y++) t[p++] = 1;
      p += 2;
      for (int y = 0; y < JJ[x]; y++) { t[p] = 1; p += 2; }
      t[p++] = 1;
      int s = ST[x] - 'A';
      long z = 0;
      runs++;
      while (z < 20000000) {
        int r = t[p];
        if (s == 2 && !r) {
          int w = 0;
          for (int i = 0; i <= n; i++) if (P[i] <= p) w = i;
          printf("halt: arrival %c %d %d, in piece %d from the end; pieces:", ST[x], AA[x], JJ[x], n - w);
          for (int i = n - M - 6; i < n; i++) printf("%s(%d,%d)", i == n - M ? " | " : " ", A[i], K[i]);
          printf("\n");
          h++;
          break;
        }
        t[p] = W[s][r]; p += D[s][r]; s = S[s][r]; z++;
        if (p < bound) break;
      }
    }
    halts += h;
    if (h) arrh++;
  }
  printf("MODE %d, M = %d: %ld turns, %ld halts (from %ld of %d arrivals)\n", mode, M, runs, halts, arrh, NA);
  return 0;
}
