// One sweep from the left end of EVERY tape of N cells: which ones halt, and do they all have four 1s in a row?
// usage: g++ -O2 -fopenmp -o all_tapes c/all_tapes.cpp && ./all_tapes 20
#include <cstdio>
#include <cstdlib>
#include <cstring>

static const char *TM = "1RB0LE1LC0RA1LD0RC1LE1LF1LA0LC0LA---";

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 20;
    long halt = 0, without = 0, without2 = 0, without3 = 0, unfinished = 0;
#pragma omp parallel for reduction(+ : halt, without, without2, without3, unfinished)
    for (long m = 0; m < 1L << n; m++) {
        static thread_local char t[4096];
        memset(t, 0, sizeof t);
        int p = 1000, left = p, q = 0, end = 0;
        t[p] = 1;                                   // state A on a 1, blank on the left
        for (int i = 0; i < n; i++) t[p + 1 + i] = m >> i & 1;
        for (long s = 0; s < 200000 && !end; s++) {
            int x = t[p];
            if (q == 5 && x) { end = 1; break; }    // F1: halt
            const char *a = TM + 3 * (2 * q + x);
            t[p] = a[0] - '0';
            p += a[1] == 'R' ? 1 : -1;
            q = a[2] - 'A';
            if (p < left) left = p;
            if (q == 0 && t[p] && p == left) end = 2; // back at the left end
        }
        if (!end) unfinished++;
        if (end != 1) continue;
        halt++;
        int run = 1, four = 0;                      // the head cell is a 1
        for (int i = 0; i < n; i++) { run = m >> i & 1 ? run + 1 : 0; if (run >= 4) four = 1; }
        if (!four) without++;
        int two = (m & 31) == 30;                   // 01111 right after the head, or 001111 anywhere
        for (int i = 0; i + 6 <= n; i++) two |= (m >> i & 63) == 60;
        int fuel1 = (m & 3) == 1 && (m >> 2 & 3) != 1; // one 10 right of the head, then something else
        if (!two && fuel1) without2++;
        if (!two && !fuel1) without3++;
    }
    printf("tapes of %d cells: %ld, halting in the sweep: %ld, of these without four 1s in a row: %ld, without them behind two 0s (or behind the head and one 0): %ld with fuel 1, %ld with other fuel, unfinished: %ld\n",
           n, 1L << n, halt, without, without2, without3, unfinished);
}
