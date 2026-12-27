/* Plain run of 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD--- from a round tape: blocks of 1s of the given lengths separated by single
   0s, then a block of length 1, the head in A on the first blank right of it.

   gcc -O2 -o from_list from_list.c;  ./from_list STEPS LENGTH LENGTH ...
   ./from_list 1e10 12 5 5 8 2 2 5 5 5 5 5 8 5 5 8 5 5 5 5 8 5 8 5 5 5 5 8 2 2 2 17 $(yes 2 | head -23)      halts */
#include <stdio.h>
#include <stdlib.h>
#define N (1 << 24)
static unsigned char tape[N];
int main(int c, char **v) {
    const char *m = "1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---";
    int write[12], move[12], next[12];
    for (int k = 0; k < 12; k++) {
        const char *t = m + 7 * (k / 2) + 3 * (k % 2);
        write[k] = t[0] == '1';
        move[k] = t[1] == 'R' ? 1 : -1;
        next[k] = t[0] == '-' ? -1 : 2 * (t[2] - 'A');
    }
    if (c < 3) return fprintf(stderr, "usage: from_list STEPS LENGTH ...\n"), 1;
    long max = (long)atof(v[1]), p = N / 2, n;
    for (int i = 2; i < c; i++, p++)
        for (int j = atoi(v[i]); j-- > 0;) tape[p++] = 1;
    tape[p++] = 1;
    int q = 0;
    for (n = 0; n < max; n++) {
        int k = q + tape[p];
        if (next[k] < 0) return printf("halts: F reads a 1 after %ld steps\n", n), 0;
        tape[p] = write[k];
        p += move[k];
        q = next[k];
        if (p < 1 || p >= N - 1) return printf("tape too short at step %ld\n", n), 1;
    }
    printf("no halt in %ld steps\n", n);
}
