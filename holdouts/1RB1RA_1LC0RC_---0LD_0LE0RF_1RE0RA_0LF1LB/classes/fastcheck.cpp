// fastcheck N0 N1 [R]: fnum (with the fused cutting cycle) equals fslow (plain rule by rule) for N0 <= n < N1, and for R random n below 2^62.
#include "bmap.h"
#include <random>
static ll fslow(ll n, ll limit) {
    State<Num> s; start(s, (Num)n);
    for (ll i = 0; i < limit; i++) {
        // the generic step without the fused path
        if (s.q == 4 && s.R.n && ge(s.R.at(0), 8) && eq(s.R.at(1), 0)) { Num r0 = s.R.at(0); Num k = (r0 >> 2) - 1, p = s.L.at(0) + 3 * k, nn = r0 - 4 * k, m = s.R.at(2) + k; s.L.pop(1); s.L.push(p); s.R.pop(3); s.R.push(m); s.R.push(0); s.R.push(nn); }
        else if (s.q == 4 && !s.R.n) s.q = FOREVER;
        else if (s.q == 3 && s.R.at(0) == 0 && s.R.at(1) == 0 && s.L.at(0) >= 1) { Num m = s.R.at(2) + s.L.at(0); s.L.pop(1); s.L.push(0); s.R.pop(3); s.R.push(m); s.R.push(0); s.R.push(0); }
        else if (s.q == 5 && !s.L.n && s.R.at(0) == 0) s.q = FOREVER;
        else base(s);
        if (s.q >= HALT) return s.q == HALT ? -1 : s.q == BAD ? -2 : -3;
        if (single(s)) return s.R.a[0];
    }
    return -4;
}
int main(int c, char **v) {
    ll bad = 0, cnt = 0; std::mt19937_64 g(7);
    for (ll n = atoll(v[1]); n < atoll(v[2]); n++, cnt++) if (fslow(n, 1000000) != fnum(n, 1000000)) { if (bad++ < 5) printf("differ at %lld\n", n); }
    for (ll i = 0; i < (c > 3 ? atoll(v[3]) : 0); i++, cnt++) { ll n = g() >> 2; if (fslow(n, 1000000) != fnum(n, 1000000)) { if (bad++ < 5) printf("differ at %lld\n", n); } }
    printf("%lld sizes, %lld differ\n", cnt, bad); return bad != 0;
}
