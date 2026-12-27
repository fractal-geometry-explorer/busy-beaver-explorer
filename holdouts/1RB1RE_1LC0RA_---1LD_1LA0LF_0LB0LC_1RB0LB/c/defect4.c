// Which short lists let one defect of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB halt inside the tape (27 December 2026).
// Every list of L pieces (a even, 2 <= a <= AM, 1 <= k <= KM, k in {1, 2, 4} or the piece in I0) is put to the right of
// three stoppers (8, 3); C enters a block 111 placed on its right (as defect_pass in py/pairmap.py).  For each list the
// outcome is a halt, or the head coming back out on the right.  The program checks that every halting list has the
// pattern
//     a piece (a, 1) with a other than 2 and 4, then only passable pieces (a = 2 mod 4, or (4, 1)), then (a', 1) with
//     a' = 2 mod 4
// (in lists of 5 pieces a few halts have only the weaker condition below), and that every halting list has two
// different pieces (a, 1) and (a', 1), a other than 2 and 4, a' = 2 mod 4 (the weaker condition), and prints the counts.  usage: gcc -O2 -o defect4 defect4.c && ./defect4 4 12 7     (10 s; ./defect4 4 16 9: 2 min)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 4000
static const int W[6][2] = {{1, 1}, {1, 0}, {9, 1}, {1, 0}, {0, 0}, {1, 0}};
static const int D[6][2] = {{1, 1}, {-1, 1}, {0, -1}, {-1, -1}, {-1, -1}, {1, -1}};
static const int S[6][2] = {{1, 4}, {2, 0}, {-1, 3}, {0, 5}, {1, 2}, {1, 1}};
static unsigned char t[N];
static int PA[256], PK[256], np = 0;
static int I0(int a, int k) { return a % 2 == 0 && a >= 2 && k >= 1 && k != 2 && k != 4 && (k != 1 || a == 4); }
static int put(int p, int a, int k) {
  for (int x = 0; x < a; x++) t[p++] = 1;
  p += 2;
  for (int x = 0; x < k; x++) { t[p] = 1; p += 2; }
  return p;
}
// 1 halt, 0 back out on the right, 2 undecided
static int pass(const int *idx, int L) {
  memset(t, 0, N);
  int p = 1000;
  for (int g = 0; g < 3; g++) p = put(p, 8, 3);
  for (int j = 0; j < L; j++) p = put(p, PA[idx[j]], PK[idx[j]]);
  t[p] = t[p + 1] = t[p + 2] = 1;
  int end = p + 3, s = 2;
  p += 2;
  for (long z = 0; z < 10000000; z++) {
    int r = t[p];
    if (s == 2 && !r) return 1;
    t[p] = W[s][r]; p += D[s][r]; s = S[s][r];
    if (p >= end) return 0;
  }
  return 2;
}
static int pattern(const int *idx, int L) {
  for (int i = 0; i < L; i++) {
    int a = PA[idx[i]], k = PK[idx[i]];
    if (k != 1 || a == 2 || a == 4) continue;
    for (int j = i + 1; j < L; j++) {
      int b = PA[idx[j]], m = PK[idx[j]];
      if (m == 1 && b % 4 == 2) return 1;
      if (!(b % 4 == 2 || (b == 4 && m == 1))) break;
    }
  }
  return 0;
}
static int weak(const int *idx, int L) {
  for (int i = 0; i < L; i++)
    for (int j = 0; j < L; j++) {
      int a = PA[idx[i]], k = PK[idx[i]], b = PA[idx[j]], m = PK[idx[j]];
      if (i != j && k == 1 && m == 1 && a != 2 && a != 4 && b % 4 == 2) return 1;
    }
  return 0;
}
int main(int argc, char **argv) {
  if (argc < 4) return 1;
  int L = atoi(argv[1]), AM = atoi(argv[2]), KM = atoi(argv[3]);
  for (int a = 2; a <= AM; a += 2)
    for (int k = 1; k <= KM; k++)
      if (I0(a, k) || k == 1 || k == 2 || k == 4) { PA[np] = a; PK[np] = k; np++; }
  int idx[16] = {0};
  long tot = 0, halts = 0, halts_I0 = 0, unexplained = 0, unweak = 0, undecided = 0, patterns = 0;
  for (;;) {
    int o = pass(idx, L), pat = pattern(idx, L), allI0 = 1;
    for (int j = 0; j < L; j++) if (!I0(PA[idx[j]], PK[idx[j]])) allI0 = 0;
    tot++; patterns += pat;
    if (o == 2) undecided++;
    if (o == 1) {
      halts++;
      if (allI0) halts_I0++;
      if (!pat) {
        unexplained++;
        for (int j = 0; j < L; j++) printf("(%d, %d) ", PA[idx[j]], PK[idx[j]]);
        printf("halts without the pattern\n");
      }
      if (!weak(idx, L)) {
        unweak++;
        for (int j = 0; j < L; j++) printf("(%d, %d) ", PA[idx[j]], PK[idx[j]]);
        printf("halts without the weaker condition\n");
      }
    }
    int j = L - 1;
    while (j >= 0 && ++idx[j] == np) idx[j--] = 0;
    if (j < 0) break;
  }
  printf("%d pieces, %ld lists of %d: %ld halt (%ld of them with all pieces in I0), %ld undecided; %ld lists have the"
         " pattern; halts without it: %ld; halts without the weaker condition: %ld\n", np, tot, L, halts, halts_I0,
         undecided, patterns, unexplained, unweak);
  return unweak || undecided;
}
