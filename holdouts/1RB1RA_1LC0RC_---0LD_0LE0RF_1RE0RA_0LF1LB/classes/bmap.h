// The block map of 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB with its two loops done in one jump, for a number type N
// (a plain number, or c0 + c1 t for a whole residue class).  The base rules are generated from the table proved in
// Lean (rules.inc, made by "python3 rules.py emit"); glide and bounce are the two derived rules of rules.py.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>
typedef long long ll;
struct Split {};
enum { HALT = 6, BAD = 7, FOREVER = 8 };
#ifdef BIG                                                             // sizes up to 2^120
typedef __int128 Num;
#else
typedef ll Num;
#endif
static inline bool ge(Num x, ll c) { return x >= c; }
static inline bool eq(Num x, ll c) { return x == c; }
static inline Num sub(Num x, ll c) { return x - c; }
static inline Num add(Num x, Num y) { return x + y; }
static inline Num quarter(Num x) { return x >> 2; }                 // x / 4 rounded down
static inline Num mul(Num x, ll c) { return x * c; }
struct Aff { ll a, b; };                                              // a + b t for all t >= 1 (b >= 0)
static inline bool ge(Aff x, ll c) { if (!x.b) return x.a >= c; if (x.a + x.b >= c) return true; throw Split(); }
static inline bool eq(Aff x, ll c) { if (!x.b) return x.a == c; if (x.a + x.b > c) return false; throw Split(); }
static inline Aff sub(Aff x, ll c) { x.a -= c; return x; }
static inline Aff add(Aff x, Aff y) { x.a += y.a; x.b += y.b; return x; }
static inline Aff quarter(Aff x) { if (x.b & 3) throw Split(); x.a >>= 2; x.b >>= 2; return x; }
static inline Aff mul(Aff x, ll c) { x.a *= c; x.b *= c; return x; }
template <class N> struct Mk; 
template <> struct Mk<Num> { static Num num(ll c) { return c; } };
template <> struct Mk<Aff> { static Aff num(ll c) { Aff x = {c, 0}; return x; } };
template <class N> struct Stack {                                     // top = the block nearest to the head
    enum { CAP = 512 }; N a[CAP]; int n;
    Stack() : n(0) {}
    Stack(const Stack &o) : n(o.n) { memcpy(a, o.a, n * sizeof(N)); }
    Stack &operator=(const Stack &o) { n = o.n; memcpy(a, o.a, n * sizeof(N)); return *this; }
    N at(int i) const { return i < n ? a[n - 1 - i] : Mk<N>::num(0); }
    // asks in advance what push will ask after pop(k), so that a Split leaves the list as it was
    void chk(int k, std::initializer_list<N> x) const { if (n > k) return; for (N y : x) if (!eq(y, 0)) return; }
    void pop(int k) { n = n > k ? n - k : 0; }
    void push(N x) { if (!n && eq(x, 0)) return; if (n >= CAP) { fprintf(stderr, "list too long\n"); exit(3); } a[n++] = x; }   // no empty blocks at the far end
};
template <class N> struct State { int q; Stack<N> L, R; };
template <class N> static inline void base(State<N> &s) {
    N l0 = s.L.at(0), l1 = s.L.at(1), r0 = s.R.at(0), r1 = s.R.at(1);
    #define num Mk<N>::num
    switch (s.q) {
#include "rules.inc"
    }
    #undef num
}
// glide, b21, b37, bounce (if it applies) and b38 in one go, for plain numbers: the cutting cycle that most steps are.
template <class N> static inline bool fused(State<N> &) { return false; }
static inline bool fused(State<Num> &s) {
    if (s.q != 3 || s.R.at(0) || s.R.at(1)) return false;
    Num x = s.L.at(0), M = s.R.at(2) + x;
    if (M == 0 || (s.L.n == 1 && x > 0)) return false;                 // the glide alone ends on a single tape
    Num l = s.L.at(1); s.L.pop(2); s.L.push(l + 3); s.R.pop(3);       // glide x times, b21, b37: E [l+3 ..] [M ..]
    if (M >= 8 && s.R.at(0) == 0) {                                   // bounce k times
        Num k = (M >> 2) - 1, r = s.R.at(1); s.L.a[s.L.n - 1] += 3 * k; M -= 4 * k; s.R.pop(2); s.R.push(r + k); s.R.push(0);
    }
    s.L.push(M); s.q = 1; return true;                                // b38: B [M l+3+3k ..] [..]
}
template <class N> static inline void step(State<N> &s) {
    if (fused(s)) return;
    if (s.q == 4) {
        N r0 = s.R.at(0);
        if (!s.R.n) { s.q = FOREVER; return; }                        // E runs right over blank tape
        if (ge(r0, 8) && eq(s.R.at(1), 0)) {                          // bounce, k times: n - 4k is 4 .. 7
            N k = sub(quarter(r0), 1), p = add(s.L.at(0), mul(k, 3)), n = add(r0, mul(k, -4)), m = add(s.R.at(2), k);
            s.L.chk(1, {p}); s.R.chk(3, {m, Mk<N>::num(0), n});
            s.L.pop(1); s.L.push(p); s.R.pop(3); s.R.push(m); s.R.push(Mk<N>::num(0)); s.R.push(n); return;
        }
    } else if (s.q == 3) {
        N l0 = s.L.at(0);
        if (eq(s.R.at(0), 0) && eq(s.R.at(1), 0) && ge(l0, 1)) {      // glide, l0 times
            N m = add(s.R.at(2), l0);
            s.R.chk(3, {m});
            s.L.pop(1); s.L.push(Mk<N>::num(0)); s.R.pop(3); s.R.push(m); s.R.push(Mk<N>::num(0)); s.R.push(Mk<N>::num(0)); return;
        }
    } else if (s.q == 5 && !s.L.n && eq(s.R.at(0), 0)) { s.q = FOREVER; return; }   // F runs left over blank tape
    base(s);
}
template <class N> static inline bool single(const State<N> &s) { return s.q == 3 && !s.L.n && s.R.n == 3 && eq(s.R.a[2], 0) && eq(s.R.a[1], 0); }
template <class N> static inline void start(State<N> &s, N n) { s.q = 3; s.L.n = 0; s.R.n = 3; s.R.a[0] = n; s.R.a[1] = s.R.a[2] = Mk<N>::num(0); }
// the next single tape after D [] [0 0 n]: its size, or -1 halt, -2 no rule, -3 never, -4 step limit
static Num fnum(Num n, ll limit, ll *steps = 0) {
    State<Num> s; start(s, (Num)n);
    for (ll i = 0; i < limit; i++) {
        step(s); if (steps) ++*steps;
        if (s.q >= HALT) return s.q == HALT ? -1 : s.q == BAD ? -2 : -3;
        if (single(s)) return s.R.a[0];
    }
    return -4;
}
