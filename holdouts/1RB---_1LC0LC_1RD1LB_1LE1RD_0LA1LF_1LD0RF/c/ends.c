/* What happens when counters end.  Reads one word per line (cells 0 and 1), starts the machine in state B on the word's
   first cell with blank tape on both sides, and runs it.  Prints per word:
     HALT|RUN|EDGE  steps  odd  even  first
   odd, even: how often B stands on the leftmost 1 of a block with a gap of an odd (3 to 63) or even (2 to 64) number of
   0s on its left; first: the step of the first even one (-1: none).  Exactly four 0s there lead to the halt (halt4).

   gcc -O2 -o ends ends.c;  ./ends STEPS < words                                                                     */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CELLS (1 << 22)
#define GAP 64
static unsigned char tape[CELLS], write_[6][2] = {{1, 0}, {1, 0}, {1, 1}, {1, 1}, {0, 1}, {1, 0}};
static const int move[6][2] = {{1, 0}, {-1, -1}, {1, -1}, {-1, 1}, {-1, -1}, {-1, 1}};
static const int next[6][2] = {{1, 0}, {2, 2}, {3, 1}, {4, 3}, {0, 5}, {3, 5}};
static char word[CELLS / 4];

int main(int argc, char **argv) {
    long steps = argc > 1 ? atof(argv[1]) : 1e6;
    while (scanf("%1048575s", word) == 1) {
        long p = CELLS - CELLS / 4, i, first = -1, odd = 0, even = 0;
        int q = 1;
        const char *end = "RUN";
        memset(tape, 0, CELLS);
        for (i = 0; word[i]; i++)
            tape[p + i] = word[i] == '1';
        for (i = 0; i < steps; i++) {
            int b = tape[p], d;
            if (q == 0 && b) { end = "HALT"; break; }
            if (q == 1 && b && !tape[p - 1]) {
                int gap = 0;
                while (gap <= GAP && !tape[p - 1 - gap]) gap++;
                if (gap > 1 && gap <= GAP) {
                    if (gap & 1) odd++;
                    else { even++; if (first < 0) first = i; }
                }
            }
            tape[p] = write_[q][b];
            d = move[q][b];
            q = next[q][b];
            p += d;
            if (p < GAP + 2 || p > CELLS - 2) { end = "EDGE"; break; }
        }
        printf("%s %ld %ld %ld %ld\n", end, i, odd, even, first);
        fflush(stdout);
    }
    return 0;
}
