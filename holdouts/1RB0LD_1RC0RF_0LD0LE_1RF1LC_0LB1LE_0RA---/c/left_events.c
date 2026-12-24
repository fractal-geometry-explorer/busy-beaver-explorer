/* left_events.c: the small list of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- at the visits of the left end
   (left_event in py/list_model.py), with exact integers and O(log) work per visit.

   A list of blocks u, each counted in left-end visits until it is empty.  One visit: every u loses 1, every second
   visit appends a block and a digit of width 0, and an empty block joins its two digits (widths e + e' + 1) and
   multiplies everything on its right by 4.  When the first block N is used up the digit behind it must have odd width.
   The blocks sit in a segment tree with lazy maps u -> 4^a u + b and the minimum, so an empty block is found at once.
   Values above 2^120 are kept as "large"; the program stops if one of them would be needed.

   usage: left_events VISITS [AT FILE]   (from the list after visit 225,750 of the right end; memory about 45 bytes a
   visit).  AT FILE: at the first block that ends at left-end visit AT, write the blocks from left to right to FILE for
   py/first_blocks.py, one line `label high low`: the label is the sum of the widths + 1 of the digits on the left of
   the block (so consecutive first blocks have labels of the same parity exactly when the width between them is odd),
   and the block is high * 2^60 + low. */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
typedef __int128 wide;
#define LARGE (((wide)1) << 120)
static int K;
static wide *mn, *add;
static ll *e;
static unsigned char *shift;
static void stop(const char *why) { printf("stopped: %s\n", why); exit(1); }
static void apply(int v, int a, wide b) {
    if (mn[v] >= LARGE) return;
    wide size = add[v] < 0 ? -add[v] : add[v];
    mn[v] = a > 55 ? (mn[v] ? LARGE : b) : mn[v] >> (118 - 2 * a) ? LARGE : (mn[v] << (2 * a)) + b;
    if (mn[v] < LARGE && (a > 55 ? size != 0 : (size >> (118 - 2 * a)) != 0)) stop("lazy map too large");
    add[v] = (a > 55 ? 0 : add[v] * ((wide)1 << (2 * a))) + b;
    shift[v] = shift[v] + a > 200 ? 200 : shift[v] + a;
}
static void push(int v) {
    if (mn[v] >= LARGE)
        for (int w = 2 * v; w <= 2 * v + 1; w++) { mn[w] = LARGE; shift[w] = 0; add[w] = 0; }
    else if (shift[v] || add[v]) { apply(2 * v, shift[v], add[v]); apply(2 * v + 1, shift[v], add[v]); }
    shift[v] = 0; add[v] = 0;
}
static void pull(int v) { mn[v] = mn[2 * v] < mn[2 * v + 1] ? mn[2 * v] : mn[2 * v + 1]; }
static void range(int v, int l, int r, int a, int b, int s, wide c) {   /* u -> 4^s u + c on [a, b] */
    if (a > r || b < l) return;
    if (a <= l && r <= b) { apply(v, s, c); return; }
    push(v);
    int m = (l + r) / 2;
    range(2 * v, l, m, a, b, s, c); range(2 * v + 1, m + 1, r, a, b, s, c);
    pull(v);
}
static void set(int v, int l, int r, int p, wide x) {
    if (l == r) { mn[v] = x; shift[v] = 0; add[v] = 0; return; }
    push(v);
    int m = (l + r) / 2;
    if (p <= m) set(2 * v, l, m, p, x); else set(2 * v + 1, m + 1, r, p, x);
    pull(v);
}
static wide get(int p) {
    int v = 1, l = 0, r = K - 1;
    while (l < r) { push(v); int m = (l + r) / 2; if (p <= m) { v = 2 * v; r = m; } else { v = 2 * v + 1; l = m + 1; } }
    return mn[v];
}
static int empty_block(void) {
    if (mn[1] > 0) return -1;
    int v = 1, l = 0, r = K - 1;
    while (l < r) { push(v); int m = (l + r) / 2; if (mn[2 * v] <= 0) { v = 2 * v; r = m; } else { v = 2 * v + 1; l = m + 1; } }
    return l;
}
int main(int argc, char **argv) {
    ll T = argc > 1 ? (ll)atof(argv[1]) : 1000000;
    for (K = 1; K < T / 2 + 100; K *= 2);
    mn = malloc(32LL * K); add = calloc(2LL * K, 16); shift = calloc(2LL * K, 1); e = calloc(K + 1, 8);
    int *next = malloc(4LL * (K + 1));
    for (int i = 0; i < 2 * K; i++) mn[i] = LARGE;
    ll e0[] = {3, 1, 2, 2, 1, 0}, u0[] = {192, 448, 88, 112, 32};
    for (int i = 0; i < 6; i++) { e[i] = e0[i]; next[i] = i + 1; if (i < 5) set(1, 0, K - 1, i, u0[i]); }
    /* block i is on the right of digit i; the block of the last digit is ux, the growing one */
    int head = 0, last = 5, made = 6, quiet = 1, digits = 6;
    ll N = 192, ux = 0, lead = -1;
    for (ll t = 1; t <= T; t++) {
        int from = head;
        if (lead < 0) N--; else { lead--; from = next[head]; }
        if (from <= last) range(1, 0, K - 1, from, last, 0, -1);
        ux++;
        if (!quiet) {
            set(1, 0, K - 1, last, ux);
            next[last] = made; next[made] = made + 1; last = made++; ux = 0; digits++;
        }
        quiet ^= 1;
        if (lead == 0) {
            wide u = get(head);
            if (u >= LARGE >> 60) stop("the next first block is too large");
            N = 3 * (ll)u - (3 * e[head] + 1) / 2;
            if (N <= 0) stop("first block used up before its digit");
            set(1, 0, K - 1, head, LARGE);
            head = next[head]; digits--; lead = -1;
            printf("  visit %lld: the next first block holds 4*%lld copies\n", t, N);
        }
        for (int z; (z = empty_block()) >= 0; ux *= 4) {
            int d = next[z];
            e[z] += e[d] + 1; digits--;
            if (ux > (ll)1 << 59) stop("last block too large");
            if (d == last) { last = z; set(1, 0, K - 1, z, LARGE); }
            else {
                wide w = get(d);
                set(1, 0, K - 1, d, LARGE); set(1, 0, K - 1, z, w);
                next[z] = next[d];
                range(1, 0, K - 1, z, last, 1, 0);
            }
        }
        if (lead < 0 && N == 0) {
            printf("visit %lld: a first block ends; width of the digit behind it %lld, digits %d\n", t, e[head], digits);
            fflush(stdout);
            if (argc > 3 && t == atoll(argv[2])) {
                FILE *f = fopen(argv[3], "w");
                ll label = 0;
                for (int q = head; q != last; q = next[q]) {
                    wide u = get(q);
                    if (u >= LARGE) break;
                    label += e[q] + 1;
                    fprintf(f, "%lld %lld %lld\n", label, (ll)(u >> 60), (ll)(u & (((wide)1 << 60) - 1)));
                }
                fclose(f);
            }
            if (e[head] % 2 == 0) stop("even width");
            lead = 2 * e[head] + 1;
            if (head != last) range(1, 0, K - 1, next[head], last, 1, 0);
            ux *= 4;
        }
    }
    printf("after %lld left-end visits: first block 4*%lld, digits %d\n", T, N, digits);
    return 0;
}
