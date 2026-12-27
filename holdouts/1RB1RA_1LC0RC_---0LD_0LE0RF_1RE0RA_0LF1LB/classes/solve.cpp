// solve D: halting sizes n < 2^117 of the single tapes D [] [0 0 n], found without going through the sizes.
//
// Every halting size looked at ends in two blocks B [X Y] [] with Y = 2^j, j odd; from there the machine halts for
// every X.  A whole residue class n = r + 2^d t is run with block lengths a + b t.  Wherever it stands at B [X Y] []
// with Y = a + b t, the equation a + b t = 2^j is solved for t, for every odd j.  Classes are split up to depth D;
// what still needs splitting there is given up (about 2^(-0.09 D) of all sizes), so the list is not complete.
// Output: size, j, depth of the class.   g++ -O2 -o solve solve.cpp && ./solve 27 | sort -u
#include "bmap.h"
#include <string>
static const int JM = 117; static int D;
static void hits(const State<Aff> &s, ll r, int d) {
    if (s.q != 1 || s.R.n || s.L.n != 2 || !s.L.a[1].b) return;
    Aff y = s.L.a[1]; ll m = 2 % y.b; __int128 p = 2;
    for (int j = 1; j <= JM; j += 2, p *= 4, m = (__int128)m * 4 % y.b) {
        if ((m - y.a % y.b) % y.b) continue;
        __int128 t = (p - y.a) / y.b; if (t > (__int128)1 << (JM - d)) continue;
        __int128 n = r + t * ((__int128)1 << d);
        if (t < 1 || n > (__int128)1 << JM) continue;
        std::string o; for (; n; n /= 10) o.insert(o.begin(), '0' + (int)(n % 10));
        printf("%s %d %d\n", o.c_str(), j, d);
    }
}
static void halve(State<Aff> &s, int odd) {                           // t = 2 t' + odd
    for (int i = 0; i < s.L.n; i++) { if (odd) s.L.a[i].a += s.L.a[i].b; s.L.a[i].b *= 2; }
    for (int i = 0; i < s.R.n; i++) { if (odd) s.R.a[i].a += s.R.a[i].b; s.R.a[i].b *= 2; }
}
static void run(State<Aff> &s, ll r, int d, bool first) {             // s: the state reached from n = r + 2^d t
    for (;;) {
        try {
            if (single(s) && !first) return;
            first = false; step(s); hits(s, r, d);
        } catch (Split &) {
            if (d + 1 >= D) return;
            State<Aff> h = s; halve(h, 1); run(h, r + (1LL << d), d + 1, false);
            halve(s, 0); run(s, r, d + 1, false); return;
        }
        if (s.q >= HALT) return;
    }
}
int main(int, char **v) {
    D = atoi(v[1]);
    for (ll r = 0; r < 64; r++) { State<Aff> s; Aff n = {r, 64}; start(s, n); run(s, r, 6, true); }
}
