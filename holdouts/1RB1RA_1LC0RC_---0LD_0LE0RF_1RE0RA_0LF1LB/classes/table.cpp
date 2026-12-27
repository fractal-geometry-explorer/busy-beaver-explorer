// table N0 N1 [LIMIT]: n f(n) for each single tape size; HALT, NEVER, LIMIT.
#include "bmap.h"
int main(int c, char **v) {
    ll lim = c > 3 ? atoll(v[3]) : 20000;
    for (ll n = atoll(v[1]); n <= atoll(v[2]); n++) {
        ll r = fnum(n, lim);
        if (r > 0) printf("%lld %lld\n", n, r); else printf("%lld %s\n", n, r == -1 ? "HALT" : r == -3 ? "NEVER" : r == -4 ? "None" : "BAD");
    }
}
