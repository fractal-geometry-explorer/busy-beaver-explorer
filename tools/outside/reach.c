/* reach MACHINE MAXSTEPS < pairs: each line holds two tapes, "state left|head|right;state left|head|right" (both halves
   read outwards from the head), or one tape and "halt". Runs the machine from the first tape and prints, one line each, the
   number of steps (at least 1) after which it is on the second one or halts, or -1 if that does not happen. gcc -O2. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 400000
static unsigned char a[N], b[N];
static char buf[1 << 20];

static int load(char *t, unsigned char *c, int *q) {
    memset(c, 0, N);
    *q = 2 * atoi(t);
    char *l = strchr(t, ' ') + 1, *m = strchr(l, '|');
    for (char *x = l; x < m; x++) c[N / 2 - 1 - (x - l)] = *x - '0';
    c[N / 2] = m[1] - '0';
    for (int i = 0; m[3 + i] == '0' || m[3 + i] == '1'; i++) c[N / 2 + 1 + i] = m[3 + i] - '0';
    return 0;
}

int main(int argc, char **argv) {
    int w[12], d[12], nx[12], q, qb;
    long max = atof(argv[2]);
    for (int i = 0; i < 12; i++) {
        const char *c = argv[1] + i / 2 * 7 + i % 2 * 3;
        nx[i] = *c == '-' ? -1 : (c[2] - 'A') * 2;
        w[i] = *c - '0';
        d[i] = c[1] == 'R' ? 1 : -1;
    }
    while (fgets(buf, sizeof buf, stdin)) {
        char *t = strchr(buf, ';');
        *t++ = 0;
        int halt = !strncmp(t, "halt", 4), p = N / 2, lo = p, hi = p, ones = 0, onesb = 0, bl = N, bh = 0;
        long s, r = -1;
        load(buf, a, &q);
        if (!halt) load(t, b, &qb);
        for (int i = 0; i < N; i++) {
            if (a[i]) { ones++; if (i < lo) lo = i; if (i > hi) hi = i; }
            if (!halt && b[i]) { onesb++; if (i < bl) bl = i; if (i > bh) bh = i; }
        }
        for (s = 0; s <= max; s++) {
            if (!halt && s && q == qb && ones == onesb && a[p] == b[N / 2]) {
                int o = p - N / 2;
                if (bl + o > 0 && bh + o < N && (!onesb || !memcmp(a + bl + o, b + bl, bh - bl + 1))) { r = s; break; }
            }
            int i = q + a[p];
            if (nx[i] < 0) { if (halt) r = s; break; }
            ones += w[i] - a[p];
            a[p] = w[i];
            p += d[i];
            q = nx[i];
            if (p < 2 || p > N - 3) break;
        }
        printf("%ld\n", r);
    }
    return 0;
}
