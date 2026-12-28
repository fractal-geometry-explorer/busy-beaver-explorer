/* Lists of allowed pieces, as long as you like, on which 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB halts.
 *
 * Tape: (8,8)(2,6)(8,3)(6,7)(10,5) (2,5)^n (2,7)(14,10) 1 00 10 1 B> 0^inf, where (a,k) = 1^a 00 (10)^k.
 * Prints, for n = 0 .. N, the steps to the halt, the arrivals at a new right cell and where the head halts,
 * and checks the steps against 4299 + 524 n + 60 n^2.
 *
 *   gcc -O2 -o /tmp/longhalts c/longhalts.c && /tmp/longhalts 200
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const int W[12] = {1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0};
static const int M[12] = {1, 1, -1, 1, 0, -1, -1, -1, -1, -1, 1, -1};
static const int S[12] = {1, 4, 2, 0, -1, 3, 0, 5, 1, 2, 1, 1};

enum { SIZE = 1 << 20, START = 1 << 18 };
static unsigned char tape[SIZE];
static int end;

static void piece(int a, int k) {
    for (int i = 0; i < a; i++) tape[end++] = 1;
    end += 2;
    for (int i = 0; i < k; i++) { tape[end] = 1; end += 2; }
}

int main(int argc, char **argv) {
    int last = argc > 1 ? atoi(argv[1]) : 60, bad = 0;
    for (int n = 0; n <= last; n++) {
        memset(tape, 0, sizeof tape);
        end = START;
        piece(8, 8); piece(2, 6); piece(8, 3); piece(6, 7); piece(10, 5);
        for (int i = 0; i < n; i++) piece(2, 5);
        piece(2, 7); piece(14, 10);
        for (const char *c = "100101"; *c; c++) tape[end++] = (unsigned char)(*c - '0');
        int pos = end, right = end, q = 1, arrivals = 0;
        long steps = 0;
        while (!(q == 2 && !tape[pos])) {
            int i = 2 * q + tape[pos];
            tape[pos] = (unsigned char)W[i];
            pos += M[i];
            q = S[i];
            steps++;
            if (pos > right) { right = pos; arrivals++; }
            if (pos < 2 || pos > SIZE - 2 || steps > 2000000000L) { puts("no halt found"); return 1; }
        }
        long want = 4299 + 524L * n + 60L * n * n;
        if (steps != want) bad++;
        if (n < 5 || n == last)
            printf("n = %d: %d pieces, halts after %ld steps (formula %ld), %d arrivals, head %d cells right of the first 1\n",
                   n, n + 7, steps, want, arrivals, pos - START);
    }
    printf("%d of %d differ from the formula\n", bad, last + 1);
    return bad != 0;
}
