/* one trip on the raw machine; tape cells in t[lo..], head at the end; returns new end, -1 halt, -2 no room, -3 long */
static const char *M = "1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---";
int trip(unsigned char *t, int size, int p, long long limit) {
    int q = 5, hi = p;
    for (long long k = 0; k < limit; k++) {
        const char *r = M + 7 * q + 3 * t[p];
        if (r[0] == '-') return -1;
        t[p] = r[0] - '0'; p += r[1] == 'R' ? 1 : -1; q = r[2] - 'A';
        if (p < 2 || p > size - 2) return -2;
        if (p > hi) hi = p;
        if (q == 5 && p == hi && !t[p]) return p;
    }
    return -3;
}
