/* oddstarts.c: `next` of lean/Phases.lean (as in c/psq.c) from PS 0 2; prints every odd-stretch start PS 0 c0
   (c0 odd) with the nearest member h = 2^(t+3) - 2t - 5 of the halting family of lean/Odd.lean (halts_iff_start).
   usage: oddstarts PHASES */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll; typedef unsigned long long ull;
static ll hfam(int t) { return (1LL << (t + 3)) - 2LL * t - 5; }
int main(int argc, char **argv) {
    ull N = strtoull(argv[1], 0, 10);
    int ps = 1; ll a = 0, m = 0, c = 2; ull i = 0, npass = 0, nodd = 0;
    for (; i < N; i++) {
        if (ps) {
            npass++;
            if (c <= 1) { printf("HALT phase %llu PS %lld %lld\n", i, a, c); return 1; }
            if (a == 0 && (c & 1)) {
                int best = 0; for (int t = 0; t < 58; t++) if (llabs(hfam(t) - c) < llabs(hfam(best) - c)) best = t;
                nodd++;
                printf("start phase %llu pass %llu c0 %lld  nearest h(t=%d) %lld  c0-h %lld\n", i, npass, c, best, hfam(best), c - hfam(best));
            }
            if (a == 0 && c == 2) { c = 5; continue; }
            if (a == 0) { a = 2; c = c - 2; continue; }
            ps = 0; m = 2; a = a - 1; continue;
        }
        ll R = a;
        if (R >= 1 && m >= 2 && c >= 3) { ll j = R < (c - 1) / 2 ? R : (c - 1) / 2; a = R - j; m = m + 2 * j; c = c - 2 * j; continue; }
        if (R == 0 && m >= 2 && c >= 5) { ps = 1; a = m + 2; c = c - 4; continue; }
        if (R == 0 && m >= 2 && c >= 1 && c <= 4) { ll mm = m - 2; ll t[5] = {0, 2 * mm + 8, 2 * mm + 6, 2 * mm + 11, 2 * mm + 9}; ps = 1; a = 0; c = t[c]; continue; }
        if (R == 1 && m >= 2 && (c == 1 || c == 2)) { ll mm = m - 2; ps = 1; a = 2; c = c == 1 ? 2 * mm + 6 : 2 * mm + 4; continue; }
        if (R >= 2 && m >= 2 && (c == 1 || c == 2)) { ll mm = m - 2; a = R - 2; m = 2; c = c == 1 ? 2 * mm + 8 : 2 * mm + 6; continue; }
        printf("NONE\n"); return 2;
    }
    printf("done %llu phases, %llu pass starts, %llu odd-stretch starts, no halt; last %s %lld %lld %lld\n", i, npass, nodd, ps ? "PS" : "Q", a, m, c);
    return 0;
}
