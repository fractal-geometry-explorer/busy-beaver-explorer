// Every arrival of the head on new cells at the right end, from step FROM to STEPS: the state and the last N cells are
// compared with the first arrival of the same parity (the head reaches two new cells per trip).
//     gcc -O2 -o right_end right_end.c && ./right_end MACHINE 3e9 1e6 100
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SIZE (1L << 24)
static unsigned char t[SIZE];
int main(int argc, char **argv) {
  char table[37], first[2][300], cur[300];
  int k = 0, s = 0, have[2] = {0, 0};
  for (char *q = argv[1]; *q; q++)
    if (*q != '_') table[k++] = *q;
  long steps = atof(argv[2]), from = atof(argv[3]), p = SIZE / 4, hi = p, count = 0, differ = 0;
  int n_cells = atoi(argv[4]);
  for (long n = 0; n < steps; n++) {
    const char *e = table + s * 6 + t[p] * 3;
    if (*e == '-') return printf("halt at step %ld\n", n), 1;
    t[p] = *e - '0';
    p += e[1] == 'R' ? 1 : -1;
    s = e[2] - 'A';
    if (p > hi) {
      hi = p;
      if (n < from) continue;
      for (int j = 0; j < n_cells; j++) cur[j] = '0' + t[p - n_cells + j];
      cur[n_cells] = 'A' + s;
      cur[n_cells + 1] = 0;
      int par = count++ % 2;
      if (!have[par]) strcpy(first[par], cur), have[par] = 1;
      else if (strcmp(first[par], cur)) differ++;
    }
  }
  printf("%ld arrivals at new cells from step %ld to %ld; %ld differ from the first of their parity\n%s\n%s\n", count, from, steps,
         differ, first[0], first[1]);
}
