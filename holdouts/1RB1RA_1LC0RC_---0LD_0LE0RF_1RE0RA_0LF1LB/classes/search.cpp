// search K [D0 PART NPARTS]: the single-tape map f for every size n < 2^K, whole residue classes n = r + 2^d t at a time.
// A class runs with block lengths a + b t for all t >= 1.  Where a comparison or a division by 4 depends on t, the
// size t = 1 is run on as a plain number and the class goes on as its two halves, from the state it has reached.
#include "bmap.h"
#include <vector>
#include <ctime>
static int K; static ll classes, numbers, splits, whole; static ll gain[64], cnt[64]; static ll steps;
static std::vector<ll> open_;
struct Hit { ll n; int kind; }; static std::vector<Hit> hits;
static const ll LIMIT = 200000;
static int bits(ll n) { return n ? 64 - __builtin_clzll(n) : 0; }
static void result(ll n, int d, ll v, int kind) {                    // f(n) = v for n (d < 0), or for n + 2^d t
    if (d < 0) numbers++; else classes++;
    if (kind) { if (d >= 0) { whole++; printf("CLASS %lld + 2^%d t kind %d\n", n, d, kind); } else { hits.push_back({n, kind}); printf("SIZE %lld kind %d\n", n, kind); } fflush(stdout); return; }
    int b = d < 0 ? bits(n) : d + 1; if (v - n > gain[b]) gain[b] = v - n;                // the class starts at n + 2^d
    if (v <= n) { printf("NOT UP %lld %d: %lld\n", n, d, v); fflush(stdout); }
}
static void number(State<Num> &s, ll n) {
    for (ll i = 0; i < LIMIT; i++) {
        if (single(s) && i) { result(n, -1, s.R.a[0], 0); return; }
        step(s); steps++;
        if (s.q >= HALT) { result(n, -1, 0, s.q); return; }
    }
    result(n, -1, 0, 9);
}
static void at1(const State<Aff> &s, State<Num> &o) {
    o.q = s.q; o.L.n = s.L.n; o.R.n = s.R.n;
    for (int i = 0; i < s.L.n; i++) o.L.a[i] = s.L.a[i].a + s.L.a[i].b;
    for (int i = 0; i < s.R.n; i++) o.R.a[i] = s.R.a[i].a + s.R.a[i].b;
}
static void halve(State<Aff> &s, int odd) {                           // t = 2 t' + odd
    for (int i = 0; i < s.L.n; i++) { if (odd) s.L.a[i].a += s.L.a[i].b; s.L.a[i].b *= 2; }
    for (int i = 0; i < s.R.n; i++) { if (odd) s.R.a[i].a += s.R.a[i].b; s.R.a[i].b *= 2; }
}
static void run(State<Aff> &s, ll r, int d, bool first) {             // s: the state reached from n = r + 2^d t
    for (ll i = 0; i < LIMIT; i++) {
        try {
        if (single(s) && !first) {
            Aff v = s.R.a[0]; if (v.b != 1LL << d) { printf("SLOPE %lld %d: %lld %lld\n", r, d, v.a, v.b); fflush(stdout); }
            result(r, d, v.a, 0); return;
        }
        first = false; step(s); steps++; } catch (Split) {
            splits++; cnt[d]++;
            State<Num> o; at1(s, o); number(o, r + (1LL << d));
            if (d + 1 >= K) return;
            State<Aff> h = s; halve(h, 1); run(h, r + (1LL << d), d + 1, false);
            halve(s, 0); run(s, r, d + 1, false); return;
        }
        if (s.q >= HALT) { result(r, d, 0, s.q); return; }
    }
    result(r, d, 0, 9);
}
int main(int c, char **v) {
    K = atoi(v[1]); int D0 = c > 2 ? atoi(v[2]) : 6; ll P = c > 3 ? atoll(v[3]) : 0, NP = c > 4 ? atoll(v[4]) : 1;
    clock_t t0 = clock();
    for (ll r = P; r < 1LL << D0; r += NP) {
        if (r >= 64) { State<Num> o; start(o, r); number(o, r); }
        State<Aff> s; Aff n = {r, 1LL << D0}; start(s, n); run(s, r, D0, true);
    }
    printf("K %d classes %lld numbers %lld splits %lld steps %lld time %.1f\n", K, classes, numbers, splits, steps, double(clock() - t0) / CLOCKS_PER_SEC);
    printf("gain"); for (int b = 7; b <= K; b++) printf(" %lld", gain[b]); printf("\nsplit"); for (int d = D0; d < K; d++) printf(" %lld", cnt[d]); puts("");
}
