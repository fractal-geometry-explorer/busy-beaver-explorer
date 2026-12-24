/* Left-end records of a run, with the whole tape at each (used by py/smallwalls.py).

   usage: ./records MACHINE STEPS [TAPE HEAD STATE]
   Runs MACHINE for STEPS steps from blank tape, or from the cells TAPE (a string of 0 and 1, blank beyond) with the
   head on cell HEAD of it in state STATE.  Each time the head reaches a cell left of every cell visited so far it
   prints "L step state tape" (tape from the leftmost to the rightmost visited cell).  At a halt it prints
   "HALT step", at the end "END step state head tape".
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1 << 26)
static unsigned char tape[N];
int main(int argc, char **argv) {
    const char *M = argv[1];
    long long maxs = (long long)atof(argv[2]), s = 0;
    int T[6][2][3], st = 0;
    long h = N / 2, lo, hi, i;
    for (int q = 0; q < 6; q++)
        for (int r = 0; r < 2; r++) {
            const char *x = M + 7 * q + 3 * r;
            if (x[2] == '-') T[q][r][2] = -1;
            else { T[q][r][0] = x[0] - '0'; T[q][r][1] = x[1] == 'R' ? 1 : -1; T[q][r][2] = x[2] - 'A'; }
        }
    lo = hi = h;
    if (argc > 3) {
        long L = strlen(argv[3]);
        for (i = 0; i < L; i++) tape[h + i] = argv[3][i] - '0';
        hi = h + L - 1;
        h += atoi(argv[4]);
        st = argv[5][0] - 'A';
    }
    while (s < maxs) {
        int *a = T[st][tape[h]];
        if (a[2] < 0) { printf("HALT %lld\n", s); return 0; }
        tape[h] = a[0]; h += a[1]; st = a[2]; s++;
        if (h > hi) hi = h;
        if (h < lo) {
            lo = h;
            printf("L %lld %c ", s, 'A' + st);
            for (i = lo; i <= hi; i++) putchar('0' + tape[i]);
            putchar('\n');
        }
        if (lo < 8 || hi > N - 8) { printf("tape too small\n"); return 1; }
    }
    printf("END %lld %c %ld ", s, 'A' + st, h - lo);
    for (i = lo; i <= hi; i++) putchar('0' + tape[i]);
    putchar('\n');
    return 0;
}
