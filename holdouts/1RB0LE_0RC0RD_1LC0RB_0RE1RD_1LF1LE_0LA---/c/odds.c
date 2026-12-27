// How often does a carry past the end of the halving cascade come near a power of 2?
//
// The map (lean/Cascade.lean, py/cascade.py): halve the first block, floor(v/2) stays, the carry c = v - floor(v/2)
// goes on.  v odd: the next block gains c + 2, the one after it 1, stop.  v even: halve the next block plus c.  A
// first block that becomes 0 is dropped (this is the merge of a first block 1).  A carry past the end that is a
// power of 2 halts.
//
//   gcc -O2 -o odds odds.c -lm
//   ./odds orbit T          the orbit from (1, 1): the sum of 1/(c ln 2) over all carries c past the end, by time.
//                           1/(c ln 2) is the share of powers of 2 among numbers near c.
//   ./odds random N T SEED  N random lists with the sum the orbit has at step 1,000, each run to step T: how many halt,
//                           and the sum of 1/(c ln 2) over their carries for comparison
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static ll a[512], ends;
static int k;
static double expected;
static int step(void) {  // 1 if the map stops
    ll v = a[0], h, c;
    int i = 0;
    for (;; i++) {
        h = v / 2; c = v - h; a[i] = h;
        if (v & 1) {
            for (; k < i + 3; k++) a[k] = 0;
            a[i + 1] += c + 2; a[i + 2] += 1;
            break;
        }
        if (i + 1 >= k) {
            ends++; expected += 1 / (c * M_LN2);
            if (!(c & (c - 1))) return 1;
            for (i++; !(c & 1); i++) c = a[i] = c / 2;
            a[i] = c / 2; a[i + 1] = c - c / 2 + 2; a[i + 2] = 1; k = i + 3;
            break;
        }
        v = a[i + 1] + c;
    }
    if (a[0] == 0) memmove(a, a + 1, --k * sizeof a[0]);
    return 0;
}
int main(int n, char **s) {
    if (n > 2 && !strcmp(s[1], "orbit")) {
        ll T = atof(s[2]), next = 1000;
        double last = 0;
        a[0] = a[1] = 1; k = 2;
        for (ll t = 1; t <= T; t++) {
            if (step()) { printf("the map stops at step %lld\n", t); return 0; }
            if (t == next) {
                double mid = log(t) - M_LN2, new = expected - last;
                ll sum = 0;
                for (int j = 0; j < k; j++) sum += a[j];
                if (sum != 3 * t + 2) { puts("sum wrong"); return 1; }
                printf("step %11lld: %9lld carries past the end, sum %.4f", t, ends, expected);
                if (t > 1000) printf(" (+%.4f; fit %.4f)", new, 0.674 * 2 * M_LN2 / (mid + 3.22));
                puts("");
                last = expected; next *= 4;
            }
        }
    } else if (n > 4) {
        int N = atoi(s[2]), halts = 0;
        ll T = atof(s[3]);
        srand48(atoi(s[4]));
        for (int r = 0; r < N; r++) {
            double w[8], tot = 0;
            k = 4 + lrand48() % 4;
            for (int j = 0; j < k; j++) tot += w[j] = -log(1 - drand48());
            for (int j = 0; j < k; j++) a[j] = 1 + (ll)(w[j] / tot * 3000);
            for (ll t = 1000; t < T; t++) if (step()) { halts++; break; }
        }
        printf("%d random lists, steps 1,000 to %lld: %d halt (%.3f per list); expected %.3f per list\n", N, T, halts,
               (double)halts / N, expected / N);
    }
}
