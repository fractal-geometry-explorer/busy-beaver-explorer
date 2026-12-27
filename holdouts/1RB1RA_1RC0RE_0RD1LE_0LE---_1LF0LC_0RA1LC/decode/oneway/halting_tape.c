// The machine 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC itself, step by step, on a finite start tape made of copies, fronts and walls.
//
//   gcc -O3 -o halting_tape halting_tape.c && ./halting_tape            the halting word below (about a minute)
//   ./halting_tape WORD MAXSTEPS                                       another word, such as 5[20]14[7]11[30]14
//
// Word: the first digit c is the run left of the head, 0 1^(c+1); then entries u, each 1^u 0; [n] = n copies of the entries 1 3.
// The head starts in state B on the first cell after the first run (mode BR of decode/STACK.md).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *RULE[12] = {"1RB", "1RA", "1RC", "0RE", "0RD", "1LE", "0LE", "---", "1LF", "0LC", "0RA", "1LC"};
static const char *HALTING = "5[17000]1[3938]3[984]11[245]3[61]1[15]1[6]1414[4]14";

int main(int argc, char **argv) {
  const char *q = argc > 1 ? argv[1] : HALTING;
  const unsigned long most = argc > 2 ? strtoul(argv[2], 0, 10) : 60000000000ul;
  const long size = 64000000, origin = size / 2;
  unsigned char *t = calloc(size, 1);
  if (!t) return 1;
  long at = origin + 1, entries = 1;
  for (int i = 0; i <= *q - '0'; i++) t[at++] = 1;
  long pos = at;
  for (q++; *q; q++) {
    if (*q == '[') {
      long n = strtol(q + 1, (char **)&q, 10);
      if (at + 6 * n >= size) return 1;
      while (n-- > 0) { t[at] = 1; t[at + 2] = t[at + 3] = t[at + 4] = 1; at += 6; entries += 2; }
    } else { for (int i = 0; i < *q - '0'; i++) t[at++] = 1; at++; entries++; }
  }
  printf("%ld entries, %ld cells\n", entries, at - origin);
  int next[12], move[12], write[12];
  for (int k = 0; k < 12; k++) {
    next[k] = RULE[k][0] == '-' ? -1 : 2 * (RULE[k][2] - 'A');
    write[k] = RULE[k][0] == '1'; move[k] = RULE[k][1] == 'R' ? 1 : -1;
  }
  int s = 2;  // state B
  for (unsigned long steps = 0; steps < most; steps++) {
    const int k = s + t[pos];
    if (next[k] < 0) { printf("HALT: state %c reads %d after %lu steps\n", 'A' + s / 2, t[pos], steps); return 0; }
    t[pos] = write[k]; pos += move[k]; s = next[k];
    if (pos < 1 || pos >= size - 1) { puts("tape too small"); return 1; }
  }
  printf("no halt in %lu steps\n", most);
  return 0;
}
