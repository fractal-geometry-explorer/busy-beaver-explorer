/* Does the machine get from one tape to another?  Input lines: two words of 0 and 1, start and goal, each followed by blank tape;
   the head is in state F on the leftmost 1 in both.  Prints the steps at which the goal is there, or -1 after MAX steps.
   usage: reaches MAX < lines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define PAD 4096
static const int W[6][2] = {{1, 1}, {0, 1}, {1, 0}, {1, 0}, {1, 0}, {-1, 1}};
static const int M[6][2] = {{1, -1}, {1, -1}, {1, -1}, {1, 1}, {-1, -1}, {0, -1}};
static const int S[6][2] = {{1, 3}, {2, 4}, {3, 0}, {4, 5}, {5, 2}, {0, 1}};
static char a[1 << 20], b[1 << 20];
int main(int argc, char **argv) {
  long max = atol(argv[1]);
  while (scanf("%1048575s %1048575s", a, b) == 2) {
    size_t na = strlen(a), nb = strlen(b), n = 2 * PAD + 2 * (na + nb);
    char *t = calloc(n, 1);
    for (size_t i = 0; i < na; i++) t[PAD + i] = a[i] - '0';
    for (size_t i = 0; i < nb; i++) b[i] -= '0';
    long s = 0, p = PAD, found = -1;
    int q = 5;
    while (s < max && p > 0 && p < (long)n - 1) {
      int c = t[p];
      if (W[q][c] < 0) { found = -2; break; } /* halt */
      t[p] = W[q][c]; p += M[q][c]; q = S[q][c]; s++;
      if (q == 5 && t[p] && p + nb < n && !memcmp(t + p, b, nb) && !memchr(t, 1, p) && !memchr(t + p + nb, 1, n - p - nb)) { found = s; break; }
    }
    printf("%ld\n", found);
    free(t);
  }
}
