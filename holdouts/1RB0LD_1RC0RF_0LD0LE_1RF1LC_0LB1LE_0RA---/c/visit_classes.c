/* visit_classes.c: which trip theorem covers each visit of the right end, on the raw run from blank tape.

   A visit has the head in F on the first blank cell.  Read from the right, the tape is a block of 010, then carried
   digits 3 `011 (1010)^e 0` with a block of 010 on the left of each (or, once, directly behind another digit 3: a
   block that has run out), then the digit that is stepped: `...1` (tripd_A) or `010 010 (1010)^e 0` (tripd_B); see
   lean/Wide.lean.  Everything else is counted as "left end" if the carry gets within 40 cells of the left end of the
   tape, and as "not covered" (and printed) if not.

   usage: visit_classes STEPS */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
#define SIZE 4000000
static const char *M = "1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---";
static unsigned char t[SIZE];
static ll lo;
enum { A, B, LEFT, OTHER };
static int is(ll p, const char *w) {
    for (int i = 0; w[i]; i++) if (t[p + i] != w[i] - '0') return 0;
    return 1;
}
static int classify(ll p) {                 /* p: the cell of the head */
    int first = 1, pair = 0;
    for (;;) {
        int b = 0;
        while (is(p - 3, "010")) { b++; p -= 3; }
        if (!b && (first || pair)) break;
        pair = !b; first = 0;
        if (p < lo) return LEFT;
        if (b && t[p - 1] == 1) return A;
        ll q = p - 1;                       /* t[q] is the 0 that ends the digit */
        while (is(q - 4, "1010")) q -= 4;
        if (t[p - 1] == 0 && is(q - 3, "011")) { p = q - 3; continue; }
        if (b && is(q - 6, "010010")) return B;
        break;
    }
    return p - lo < 40 ? LEFT : OTHER;
}
int main(int argc, char **argv) {
    ll steps = argc > 1 ? (ll)atof(argv[1]) : 100000000, pos = SIZE / 4, hi = pos, visits = 0, count[4] = {0};
    int q = 0;
    lo = pos;
    for (ll n = 1; n <= steps; n++) {
        const char *r = M + 7 * q + 3 * t[pos];
        if (r[0] == '-') { printf("HALT at step %lld\n", n - 1); return 0; }
        t[pos] = r[0] - '0';
        pos += r[1] == 'R' ? 1 : -1;
        q = r[2] - 'A';
        if (pos < 100 || pos > SIZE - 100) { printf("tape too short\n"); return 1; }
        if (pos < lo) lo = pos;
        if (pos > hi) hi = pos;
        if (q == 5 && pos == hi && !t[pos]) {
            int k = classify(pos);
            visits++; count[k]++;
            if (k == OTHER) printf("not covered: visit %lld, step %lld\n", visits, n);
        }
    }
    printf("visits %lld: tripd_A %lld, tripd_B %lld, left end %lld, not covered %lld\n", visits, count[A], count[B], count[LEFT], count[OTHER]);
    return 0;
}
