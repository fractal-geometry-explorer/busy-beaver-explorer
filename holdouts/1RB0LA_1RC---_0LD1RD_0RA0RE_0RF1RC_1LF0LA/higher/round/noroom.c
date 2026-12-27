/* Plain simulation of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA from given tapes up to the next restart.
   stdin: lines "id left right" (0/1 strings, state C on the first cell of right); argv[1]: step limit per line.
   stdout: "id RESTART|HALT|LIMIT|EDGE steps tape", the tape right of the restart as runs c^k. */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static const char *TM[6][2] = {{"1RB","0LA"},{"1RC","---"},{"0LD","1RD"},{"0RA","0RE"},{"0RF","1RC"},{"1LF","0LA"}};
static const char R0[] = "1011101110110111011100111111111111111110111110110111"; /* the restart, nearest cell first */
#define N (1 << 25)
static unsigned char t[N];
static char a[1 << 20], b[1 << 20], id[256];
int main(int argc, char **argv) {
  long max = atol(argv[1]), top = N; int w[6][2], mv[6][2], nx[6][2];
  for (int s = 0; s < 6; s++) for (int x = 0; x < 2; x++) {
    const char *r = TM[s][x]; w[s][x] = r[0] == '1'; mv[s][x] = r[1] == 'R' ? 1 : -1; nx[s][x] = r[0] == '-' ? -1 : r[2] - 'A'; }
  int k = strlen(R0);
  while (scanf("%255s %1000000s %1000000s", id, a, b) == 3) {
    memset(t, 0, top + 64 > N ? N : top + 64);
    int o = 1000, la = strlen(a), lb = strlen(b), q = o + la, hi = q + lb, near = o + 200, s = 2; long n = 0; const char *res = "LIMIT";
    for (int i = 0; i < la; i++) t[o + i] = a[i] - '0';
    for (int i = 0; i < lb; i++) t[q + i] = b[i] - '0';
    for (; n < max; n++) {
      int x = t[q]; if (nx[s][x] < 0) { res = "HALT"; break; }
      if (s == 2 && q < near) {
        int i = 0; while (i < k && t[q - 1 - i] == R0[i] - '0') i++;
        if (i == k && !t[q-1-k] && !t[q-2-k] && !t[q-3-k] && !t[q-4-k]) { res = "RESTART"; break; } }
      t[q] = w[s][x]; q += mv[s][x]; s = nx[s][x]; if (q > hi) hi = q;
      if (q >= N - 2 || q < 5) { res = "EDGE"; break; } }
    top = hi + 10; printf("%s %s %ld ", id, res, n);
    if (res[0] == 'R') { while (hi > q && !t[hi]) hi--;
      for (int i = q, j; i <= hi; i = j) { for (j = i; j <= hi && t[j] == t[i]; j++); printf("%d^%d,", t[i], j - i); } }
    printf("\n"); }
}
