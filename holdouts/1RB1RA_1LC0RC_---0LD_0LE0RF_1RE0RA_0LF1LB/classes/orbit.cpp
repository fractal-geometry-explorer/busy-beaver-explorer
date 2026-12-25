// orbit N [LIMIT N1]: follows the single tapes from D [] [0 0 N] until a halt or size N1; one line per doubling:
// size, number of single tapes so far, share of all sizes visited, mean gain and mean rules used in that doubling, biggest gain.
#include "bmap.h"
int main(int c, char **v) {
    ll n = atoll(v[1]), N1 = c > 2 ? atoll(v[2]) : 1000000000LL, k = 0, k0 = 0, n0 = n, nx = 2 * n, st = 0, st0 = 0, mx = 0;
    for (; n < N1; k++) {
        ll r = fnum(n, 100000000, &st);
        if (r < 0) { printf("STOP %lld after %lld: %lld\n", n, k, r); return 0; }
        if (r - n > mx) mx = r - n;
        n = r;
        if (n >= nx) { printf("%lld %lld share %.5f gain %.3f rules %.2f max %lld\n", n, k + 1, double(k + 1 - k0) / (n - n0), double(n - n0) / (k + 1 - k0), double(st - st0) / (k + 1 - k0), mx); fflush(stdout);
            k0 = k + 1; n0 = n; st0 = st; nx = 2 * n; mx = 0; }
    }
}
