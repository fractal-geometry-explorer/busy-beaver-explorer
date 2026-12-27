// stack_plain: 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC step by step from the tape of `jumpsim3 stack`, without any jump.
// Prints the first step at which E stands on a 0 in front of exactly three 1s.
// usage: stack_plain O W STEPS     O = the outermost block (12 in the real run), W = the last wall (1916 in the real run)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SIZE 4000000000L  // cells, allocated lazily
#define LEFT 60000L       // cells left of the outermost block

int main(int argc, char **argv) {
  if (argc < 4) return 1;
  const char *table = "1RB1RF0RC1RD1LC1LA0LE1RE1RA0RB---0LC";
  int write[6][2], move[6][2], next[6][2];
  for (int i = 0; i < 12; i++) {
    write[i / 2][i % 2] = table[3 * i] - '0';
    move[i / 2][i % 2] = table[3 * i + 1] == 'R' ? 1 : -1;
    next[i / 2][i % 2] = table[3 * i + 2] - 'A';
  }
  int o = atoi(argv[1]), wall = atoi(argv[2]);
  long steps = atol(argv[3]), pos = LEFT;
  int blocks[] = {o, 3, 2, 3, 2, 2, 2, 7, wall, 2, 512, 2, 128, 2, 32, 2, 8, 2, 2, 2, 2};
  char *tape = calloc(SIZE, 1);
  if (!tape) return 1;
  for (int i = 0; i < 21; i++) {
    if (i) pos += i == 1 ? 2 : 1;
    memset(tape + pos, 1, blocks[i]);
    pos += blocks[i];
  }
  int state = 4;  // E, on the first blank cell
  for (long k = 0; k < steps; k++) {
    int h = tape[pos];
    if (state == 4 && !h && tape[pos + 1] && tape[pos + 2] && tape[pos + 3] && !tape[pos + 4]) {
      printf("outermost %d, wall %d: E on 0 1 1 1 0 at step %ld\n", o, wall, k);
      return 0;
    }
    if (state == 5 && !h) { printf("HALT at step %ld\n", k); return 0; }
    tape[pos] = write[state][h];
    pos += move[state][h];
    state = next[state][h];
    if (pos < 4 || pos > SIZE - 9) { printf("end of the array\n"); return 1; }
  }
  printf("outermost %d, wall %d: not in %ld steps\n", o, wall, steps);
  return 0;
}
