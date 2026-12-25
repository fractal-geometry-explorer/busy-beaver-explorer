/* find_tapes MACHINE STEPS < tapes: how many tapes (`state left|head|right`, both halves read outwards from the head)
   occur, in order, in the machine's run from blank tape. Prints: found, step of the last one. gcc -O2. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 400000
static unsigned char tape[N];
static char *line[2000], buf[1 << 20];

int main(int argc, char **argv) {
    int w[12], d[12], nx[12], n = 0;
    long steps = atof(argv[2]), at = 0, t;
    for (int i = 0; i < 12; i++) {
        const char *c = argv[1] + i / 2 * 7 + i % 2 * 3;
        nx[i] = *c == '-' ? -1 : (c[2] - 'A') * 2;
        w[i] = *c - '0';
        d[i] = c[1] == 'R' ? 1 : -1;
    }
    while (n < 2000 && fgets(buf, sizeof buf, stdin)) {
        buf[strcspn(buf, "\n")] = 0;
        line[n++] = strdup(buf);
    }
    int k = 0, q = 0, p = N / 2, lo = p, hi = p;
    char *l = 0, *r = 0;
    int ll = 0, lr = 0, wq = 0, wh = 0;
    for (t = 0; t < steps && k < n; t++) {
        if (!l) {                                        /* parse the next tape */
            wq = 2 * (line[k][0] - '0');
            l = line[k] + 2;
            char *b = strchr(l, '|');
            ll = b - l;
            wh = b[1] - '0';
            r = b + 3;
            lr = strlen(r);
        }
        if (q == wq && tape[p] == wh && p - ll - 1 > 0 && p + lr + 1 < N && !tape[p - ll - 1] && !tape[p + lr + 1]) {
            int i = 0, j = 0;
            while (i < ll && tape[p - 1 - i] == l[i] - '0') i++;
            if (i == ll) while (j < lr && tape[p + 1 + j] == r[j] - '0') j++;
            if (i == ll && j == lr) {
                for (i = lo; i < p - ll && !tape[i]; i++);
                for (j = hi; j > p + lr && !tape[j]; j--);
                if (i >= p - ll && j <= p + lr) { k++; at = t; l = 0; }
            }
        }
        int s = q + tape[p];
        if (nx[s] < 0) break;
        tape[p] = w[s];
        p += d[s];
        q = nx[s];
        if (p < lo) lo = p;
        if (p > hi) hi = p;
        if (p < 2 || p > N - 3) break;
    }
    printf("%d %ld\n", k, at);
    return 0;
}
