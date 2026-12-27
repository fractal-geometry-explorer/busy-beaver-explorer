/* freshright g|h TAPES SEED: random left tapes, blank right side, seven moves of lean/Moves.lean.  Prints the right side, read away from the head, whenever the
 * next left cell has never been read, in the row goL (g) or goR (h).  Stops with HALT if a halt is met.  Input of py/kept.py (sort -u the output). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static uint64_t x;
static uint64_t rnd(void) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; }
enum { O = 300, N = 520 };
static char t[N + 8];
int main(int c, char **v) {
  if (c < 4) return 2;
  char want = v[1][0];
  long tapes = atol(v[2]);
  x = atol(v[3]) * 2654435761u + 88172645463325252ull;
  while (tapes--) {
    int q = 80 + rnd() % 120, p = O, low = O, row = 'h'; /* goR reads t[p], goL reads t[p-1]; low: leftmost cell read so far */
    for (int i = 0; i < N + 8; i++) t[i] = i < O && (int)(rnd() % 256) < q;
    for (int s = 0; s < 200000 && p > O - 250 && p < N - 20; s++) {
      int read = p;
      if (p <= low && row == want && s > 30) {
        int e = N;
        while (e > p && !t[e - 1]) e--;
        if (e - p <= 60) { for (int i = p; i < e; i++) putchar(48 + t[i]); putchar('\n'); }
      }
      if (row == 'g') {
        if (!t[p - 1]) { t[p - 1] = 1; row = 'h'; read = p - 1; }
        else if (!t[p - 2]) { t[p - 2] = 1; t[p - 1] = 0; p -= 2; read = p; }
        else { t[p - 1] = t[p - 2] = 0; p -= 3; row = 'h'; read = p; }
      } else if (t[p] && !t[p + 1]) { t[p] = 0; t[p + 1] = 1; p += 2; }
      else if (!t[p] && t[p + 1]) { t[p] = 1; t[p + 1] = 0; p += 2; }
      else if (t[p]) { t[p + 1] = 0; row = 'g'; }
      else if (!t[p + 2]) { t[p] = t[p + 2] = 1; row = 'g'; }
      else {
        int j = 0;
        while (t[p - 1 - j]) j++;
        if (!t[p - 2 - j]) { puts("HALT"); return 1; }
        t[p] = t[p + 1] = 1; t[p - 1 - j] = 1; p -= j + 3; read = p;
      }
      if (read < low) low = read;
    }
  }
}
