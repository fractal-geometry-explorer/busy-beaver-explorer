// The longest run of 1s on the tape at each visit of the right end: state E on a 1, blank tape to the right.
// usage: gcc -O3 -o ends c/ends.c && ./ends 8e9
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    const char *T = "1RB0LE1RC0LB1RD1RF1RE0RB1LA0RD0RE---";
    const int N = 60000000;
    char *t = calloc(N, 1);
    int p = N / 2, lo = p, hi = p, q = 0, longest = 0;
    long steps = argc > 1 ? (long)atof(argv[1]) : 1000000000L, visits = 0, count[8] = {0};
    for (long n = 0; n < steps; n++) {
        int x = t[p];
        if (q == 'E' - 'A' && x && p == hi) {
            int run = 0, best = 0;
            for (int i = lo; i <= hi; i++) { run = t[i] ? run + 1 : 0; if (run > best) best = run; }
            visits++;
            count[best > 7 ? 7 : best]++;
            if (best > longest) longest = best;
        }
        const char *a = T + 3 * (2 * q + x);
        if (a[0] == '-') { printf("HALT after %ld steps\n", n); break; }
        t[p] = a[0] - '0';
        p += a[1] == 'R' ? 1 : -1;
        q = a[2] - 'A';
        if (p < lo) lo = p;
        if (p > hi) hi = p;
        if (lo < 5 || hi > N - 5) { printf("tape too short\n"); break; }
    }
    printf("%ld visits, longest run of 1s: %d; visits by longest run 1 to 7:", visits, longest);
    for (int i = 1; i < 8; i++) printf(" %ld", count[i]);
    printf("\n");
}
