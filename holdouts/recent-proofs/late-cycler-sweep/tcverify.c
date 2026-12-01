/* tcverify MACHINE T1 T2 SIDE(L|R): plain cell simulation; checks the translated-cycler certificate:
   at T1 and T2 the head is on a never-visited cell beyond the record edge on SIDE, same state,
   and the tape from the farthest retreat in [T1,T2] up to the head matches (shifted) at both times.
   Prints OK with period, shift, retreat, or FAIL with the reason. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll;
static int T[8][2][3], H[8][2];
int main(int c, char **v) {
    const char *m = v[1]; ll t1 = atoll(v[2]), t2 = atoll(v[3]); int R = v[4][0] == 'R';
    int q = 0; const char *p = m;
    while (*p) { for (int b = 0; b < 2; b++) { if (p[0] == '-') H[q][b] = 1; else { T[q][b][0] = p[0]-'0'; T[q][b][1] = p[1]=='R'?1:-1; T[q][b][2] = p[2]-'A'; } p += 3; } q++; if (*p == '_') p++; }
    ll N = 1LL << 27; unsigned char *tp = calloc(N, 1); ll o = N / 2, h = o, lo = o, hi = o; int st = 0;
    unsigned char *snap = 0; ll s1 = 0, e1 = 0, ext = 0; int st1 = -1; ll far = 0;
    for (ll t = 0; t <= t2; t++) {
        if (t == t1) {
            if (!(R ? h == hi + 0 && 1 : h == lo)) {}
            st1 = st; far = h;
            /* is head on a new cell beyond the edge? lo/hi include the current cell; check previous extent */
        }
        if (t >= t1) { if (R ? h < far : h > far) far = h; }
        if (t == t2) break;
        int sym = tp[h];
        if (H[st][sym]) { printf("FAIL halts at %lld\n", t); return 1; }
        tp[h] = T[st][sym][0]; h += T[st][sym][1]; st = T[st][sym][2];
        if (h <= 0 || h >= N - 1) { printf("FAIL tape\n"); return 1; }
        if (t + 1 == t1 || t + 1 == t2) {
            int fresh = R ? h > hi : h < lo;
            if (!fresh) { printf("FAIL head not on a fresh cell at %lld\n", t + 1); return 1; }
        }
        if (h < lo) lo = h; if (h > hi) hi = h;
        if (t + 1 == t1) { snap = malloc(N); memcpy(snap, tp, N); e1 = h; }
    }
    if (!snap) { printf("FAIL t1\n"); return 1; }
    if (st != st1) { printf("FAIL state\n"); return 1; }
    ll d = h - e1, len = R ? e1 - far : far - e1;
    for (ll i = 0; i <= len; i++) {
        ll a = R ? e1 - i : e1 + i, b = a + d;
        if (snap[a] != tp[b]) { printf("FAIL tape mismatch at offset %lld\n", i); return 1; }
    }
    printf("OK %s period=%lld shift=%lld retreat=%lld state=%c\n", R ? "R" : "L", t2 - t1, d, len, 'A' + st);
    return 0;
}
