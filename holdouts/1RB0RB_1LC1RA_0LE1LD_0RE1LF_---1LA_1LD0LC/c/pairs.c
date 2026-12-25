/* The left part of 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC as a chain of pairs of cells.
 *
 * Inside the left part every pair of cells is 01 or 11, and a visit is a stream of letters (states) passed from pair to
 * pair towards the left: a pair with left cell b, entered in state c, writes its new left cell and sends a word to the
 * next pair, always getting back state A (table below, from the machine's table).  The stream starts as one F at the
 * nearest pair.  This gives the same tape as direct simulation (checked after 10^5 visits).
 *
 *        b = 0      b = 1
 *   C    1, -       0, F
 *   D    0, D       1, C
 *   F    0, ED      1, DE
 *   E    1, -       0, -
 *
 * Pairs 01 pass a D unchanged, so the counter lets single D's through to Q (the leftmost 84 cells) until the
 * front of changed pairs reaches Q.
 *
 * usage: gcc -O2 -o pairs pairs.c
 *   ./pairs counter VISITS     the present stage, from the first exit in state A after step 10^6: letters reaching Q, and the front
 *   ./pairs q D_ENTRIES        Q alone under single D entries: how deep each one gets, and when one leaves Q
 *   ./pairs qk K               Q after K single D entries, as cells
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *OUT[4][2] = {{"", "F"}, {"D", "C"}, {"ED", "DE"}, {"", ""}}; /* C D F E */
static const int NB[4][2] = {{1, 0}, {0, 1}, {0, 1}, {1, 0}};
static const char *TAPE = /* Q, the leftmost 84 cells at the first exit in state A after step 10^6 */
    "110111110101010101110101111101111101010111"
    "010101011111010101110101011111110101011111";
static int idx(char c) { return c == 'C' ? 0 : c == 'D' ? 1 : c == 'F' ? 2 : 3; }

/* pass a stream through pairs b[from..to); returns the depth reached, leaves the stream that comes out in s */
static int pass(int *b, int from, int to, char *s, int *len) {
  static char t[1 << 16];
  int k = from;
  while (*len && k < to) {
    int n = 0;
    for (int i = 0; i < *len; i++) {
      int c = idx(s[i]);
      for (const char *o = OUT[c][b[k]]; *o; o++) t[n++] = *o;
      b[k] = NB[c][b[k]];
    }
    memcpy(s, t, n);
    *len = n;
    k++;
  }
  return k;
}

int main(int argc, char **argv) {
  if (argc < 3) return 1;
  char cells[800];
  strcpy(cells, TAPE);
  for (int i = 0; i < 303; i++) strcat(cells, "01");
  strcat(cells, "1111011111011111010111010101010111111101111111110101010101");  /* the left part: Q (01)^303 1111011111011111010111010101010111111101111111110101010101, 748 cells */
  int n = 374, q = 42, b[374];
  for (int k = 0; k < n; k++) b[k] = cells[2 * (n - 1 - k)] - '0';  /* nearest pair first: its left cell */
  long count = atol(argv[2]);
  char s[1 << 16];
  if (!strcmp(argv[1], "counter")) {
    long arrivals = 0, next = 1;
    for (long v = 1; v <= count; v++) {
      int len = 1;
      s[0] = 'F';
      if (pass(b, 0, n - q, s, &len) == n - q && len) {
        arrivals++;
        printf("visit %ld: arrival %ld at Q: %.*s\n", v, arrivals, len, s);
      }
      if (v == next || v == count) {
        int front = 0;
        for (int k = 0; k < n - q; k++)
          if (b[k]) front = k;
        printf("visit %ld: %ld arrivals, front at pair %d of %d\n", v, arrivals, front, n - q);
        fflush(stdout);
        next *= 4;
      }
    }
  } else {
    int deep = 0, *bq = b + n - q;
    for (long d = 1; d <= count; d++) {
      int len = 1;
      s[0] = 'D';
      int k = pass(bq, 0, q, s, &len);
      if (len) { printf("D entry %ld leaves Q on the left; first letter %c\n", d, s[0]); return 0; }
      if (!strcmp(argv[1], "q") && k > deep) { deep = k; printf("D entry %ld reaches cell %d\n", d, 84 - 2 * k); }
    }
    if (!strcmp(argv[1], "qk")) {
      for (int k = q - 1; k >= 0; k--) printf("%d1", bq[k]);
      puts("");
    } else printf("no D entry left Q within %ld\n", count);
  }
}
