/* Step-by-step check of single starts of random_starts.cpp, sharing no code with it.
   Reads lines "STATE n1 n2 ..." (or "blank" for the blank tape), runs each start one step at a time and prints the
   exact halt step and the first step after which the word 00100 stands wholly on one side of the head with 6 cells
   between it and the head.
   build: gcc -O2 direct.c -o direct      usage: direct [MAX_STEPS] < starts.txt */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SIZE (1 << 26)
static unsigned char tape[SIZE];
static const char *MACHINE = "1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE";

static int sign_at(int b) { return !tape[b] && !tape[b + 1] && tape[b + 2] && !tape[b + 3] && !tape[b + 4]; }

int main(int argc, char **argv) {
    unsigned long long max = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000000ULL;
    int w[6][2], mv[6][2], nx[6][2];
    for (int q = 0; q < 6; q++) for (int a = 0; a < 2; a++) {
        const char *t = MACHINE + 7 * q + 3 * a;
        w[q][a] = t[0] - '0'; mv[q][a] = t[1] == 'R' ? 1 : -1; nx[q][a] = t[0] == '-' ? -1 : t[2] - 'A';
    }
    char line[4096];
    while (fgets(line, sizeof line, stdin)) {
        memset(tape, 0, SIZE);
        int p = SIZE / 2, q = 0, left = SIZE / 2, n = 0, k = 0;
        line[strcspn(line, "\n")] = 0;
        if (strcmp(line, "blank")) {
            char copy[4096]; strcpy(copy, line);
            char *tok = strtok(copy, " "); q = tok[0] - 'A';
            while ((tok = strtok(0, " "))) {
                if (k++) { memcpy(tape + left + n, "\1\0\1\0\0", 5); n += 5; }
                for (int j = atoi(tok); j > 0; j--) { memcpy(tape + left + n, "\1\0\1\1\1\0", 6); n += 6; }
            }
            memcpy(tape + left + n, "\1\0\1", 3); p = left - 1;
        }
        unsigned long long s = 0, first = 0; int halt = 0;
        while (s < max && p > 32 && p < SIZE - 32) {
            int a = tape[p]; s++;
            if (nx[q][a] < 0) { halt = 1; break; }
            tape[p] = w[q][a]; p += mv[q][a]; q = nx[q][a];
            if (!first && (sign_at(p + 7) || sign_at(p - 11))) first = s;
        }
        printf("%s : %s step %llu, sign first at step %llu\n", line, halt ? "HALT" : "no halt,", s, first);
    }
    return 0;
}
