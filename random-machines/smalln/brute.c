// Independent check of smalln.c for N = 2, 3: every one of the (4N+4)^(2N) transition tables of the
// Busy Beaver count is simulated from the blank tape on its own, with no tree and no symmetry.
// Halting is exact (S(2) = 6, S(3) = 21).  A non-halting table is a cycler when its configuration after B - 1 steps
// equals an earlier one (whole history kept, compared cell by cell, no hashing).  The halt and cycler counts are the
// ones to compare with smalln; this program's shifted-repeat test is too strict to find translated cyclers (they
// leave a trail), so the rest is printed as one number.   usage: brute N [B]     (N = 3, B = 400: 7 minutes)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int N; static int W[5][2], M[5][2], T[5][2];     // T = -1 halt
#define ORG 5000
int main(int argc, char **argv) {
    N = atoi(argv[1]); long B = argc > 2 ? atol(argv[2]) : 2000; long S = N == 2 ? 6 : N == 3 ? 21 : 107;
    long opt = 4 * N + 4, total = 1; for (int i = 0; i < 2 * N; i++) total *= opt;
    long cnt[4] = {0}; long maxh = 0;
    static unsigned char tape[2 * ORG], hist[4100][2 * ORG]; static int hpos[4100], hst[4100], hlo[4100], hhi[4100];
    for (long id = 0; id < total; id++) {
        long x = id;
        for (int i = 0; i < 2 * N; i++) { int o = x % opt; x /= opt; W[i / 2][i % 2] = o & 1; M[i / 2][i % 2] = (o >> 1) & 1; T[i / 2][i % 2] = (o >> 2) >= N ? -1 : (o >> 2); }
        memset(tape, 0, sizeof tape); int pos = ORG, st = 0, lo = ORG, hi = ORG; long t; int res = 3;
        for (t = 0; t < B; t++) {
            // keep the whole history (B is small) and compare directly, no hashing
            memcpy(hist[t] + lo, tape + lo, hi - lo + 1); hpos[t] = pos; hst[t] = st; hlo[t] = lo; hhi[t] = hi;
            int sy = tape[pos];
            if (T[st][sy] < 0) { res = 0; break; }
            tape[pos] = W[st][sy]; pos += M[st][sy] ? 1 : -1; st = T[st][sy];
            if (pos < lo) lo = pos; if (pos > hi) hi = pos;
        }
        if (res == 0) { if (t + 1 > maxh) maxh = t + 1; if (t + 1 > S) { printf("BUG halts after S\n"); return 1; } }
        else {
            // cycler: the final configuration equals an earlier one.  translated: equals an earlier one after a shift.
            // (final time B-1; search earlier times with the same state.)  Sound for a deterministic machine when the
            // compared region covers every visited cell, since unvisited cells are blank on both sides.
            long u = B - 1; int found = 0;
            for (long s = u - 1; s >= 0 && !found; s--) {
                if (hst[s] != hst[u]) continue;
                int d = hpos[u] - hpos[s]; int ok = 1;
                for (int q = hlo[u] - 2; q <= hhi[u] + 2 && ok; q++) {
                    int a = (q < hlo[u] || q > hhi[u]) ? 0 : hist[u][q];
                    int qs = q - d; int b = (qs < hlo[s] || qs > hhi[s]) ? 0 : hist[s][qs];
                    if (a != b) ok = 0;
                }
                // also cells of time s outside the shifted window must be blank
                for (int q = hlo[s]; q <= hhi[s] && ok; q++) { int qu = q + d; if ((qu < hlo[u] - 2 || qu > hhi[u] + 2) && hist[s][q]) ok = 0; }
                if (ok) { found = d == 0 ? 1 : 2; }
            }
            res = found ? found : 3;
        }
        cnt[res]++;
    }
    printf("N=%d total=%ld halt=%ld cycler=%ld other_nonhalting=%ld maxhalt=%ld\n", N, total, cnt[0], cnt[1], cnt[2] + cnt[3], maxh);
    return 0;
}
