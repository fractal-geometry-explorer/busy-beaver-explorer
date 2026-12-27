// Usage: timers START TARGET [EVERY [ENDFILE]]; START comes from ../py/timer_rules.py start; build with g++ -O3 -march=native -lquadmath.
// The base-4 wall counter 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA followed as a list of timers, with rules only.
// Digit j has a time t (cycles until its run is used up) and its run modulo M = 16 * 3^17.  See ../py/timer_rules.py for the
// same rules on exact numbers.  A decision that rounding could change stops the program.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <quadmath.h>
#include <algorithm>
using namespace std;
static void die(const char* s) { printf("STOP %s\n", s); fflush(stdout); exit(3); }
#define NEED(c, s) do { if (!(c)) die(s); } while (0)
typedef int64_t i64; typedef double D; typedef __int128 F;
static const i64 P3 = 129140163, M = 16 * P3;
static i64 md(i64 x) { x %= M; return x < 0 ? x + M : x; }
static i64 mul(i64 a, i64 b) { return a * b % M; }     // M < 2^31
static vector<i64> p4; static vector<D> uu;
static i64 pw(size_t e) { while (p4.size() <= e) p4.push_back(p4.empty() ? 1 : p4.back() * 4 % M); return p4[e]; }

// a time is a + e: a is a plain number, e = m * 4^x collects everything that came from single words (far too small for a)
// it is a sum of at most NT such terms of falling, well separated size
static const int NT = 12;
typedef __float128 H;
struct Term { H m; i64 x; };
static const i64 NONE = INT64_MIN / 4;
struct E { Term t[NT]; i64 err = NONE; };              // what is not kept is below 4^err
static D pow4(int k) { return ldexp(1.0, 2 * k); }
static Term norm(H m, i64 x) { int k; frexp((D)m, &k); int h = k >= 0 ? k / 2 : -((-k + 1) / 2); return {h ? m * (H)pow4(-h) : m, x + h}; }
static E operator+(const E& p, const E& q) {
    if (p.t[0].m == 0 && p.err == NONE) return q; if (q.t[0].m == 0 && q.err == NONE) return p;
    Term all[2 * NT]; int n = 0, i = 0, j = 0; E r{}; r.err = max(p.err, q.err);
    while (i < NT && p.t[i].m != 0 || j < NT && q.t[j].m != 0) {
        bool left = j >= NT || q.t[j].m == 0 || (i < NT && p.t[i].m != 0 && p.t[i].x >= q.t[j].x); Term c = left ? p.t[i++] : q.t[j++];
        if (n && all[n - 1].x - c.x <= 20) {
            Term& l = all[n - 1]; H y = c.m * (H)pow4(-(int)(l.x - c.x)), m = l.m + y;
            if (m == 0) n--; else l = norm(m, l.x);
        } else all[n++] = c;
    }
    if (n > NT) r.err = max(r.err, all[NT].x + 1);
    for (int k = 0; k < n && k < NT; k++) r.t[k] = all[k]; return r;
}
static E operator*(H k, E p) { for (auto& t : p.t) if (t.m != 0) t = norm(k * t.m, t.x); if (p.err != NONE) { D z = fabs((D)k); p.err += z <= 1 ? 0 : z <= 4 ? 1 : z <= 16 ? 2 : 3; }; return p; }
static E third3(E p) { for (auto& t : p.t) if (t.m != 0) t = norm(t.m / 3, t.x); return p; }
// a is a whole number of units 1/S; TOP stands for "so large that it plays no part"
static const F S = (F)531441 << 20, TOP = (F)1 << 122;
struct D2 { F a; E e; };
static F sat(F x) { NEED(x > -TOP, "large negative time"); return x >= TOP ? TOP : x; }
static F divi(F x, int d) { NEED(x % d == 0, "unit too large"); return x / d; }
static D2 operator+(D2 x, D2 y) { return {x.a >= TOP || y.a >= TOP ? TOP : sat(x.a + y.a), x.e + y.e}; }
static D2 operator-(D2 x, D2 y) { return {x.a >= TOP ? TOP : sat(x.a - y.a), x.e + (H)-1 * y.e}; }
static D2 operator*(int k, D2 x) { return {x.a >= TOP ? TOP : sat(k * x.a), (H)k * x.e}; }
static D2 over(D2 x, int d) { return {x.a >= TOP ? TOP : divi(x.a, d), d == 3 ? third3(x.e) : (H)1 / d * x.e}; }
static D2 u(int j) { return {0, {{{1, 1 - (i64)j}}}}; }
// Equal parts were computed in different orders, so their difference may be rounding noise (about 4^-56 of the part) instead of 0
static void trust(const E& p, const E& q, const E& d) {
    i64 x = d.t[0].x; NEED(x > d.err + 2, "small part not kept");
    for (auto e : {&p, &q}) for (auto& t : e->t) NEED(t.m == 0 || x > t.x - 48 || x < t.x - 64, "small part may be rounding noise");
}
static bool less2(D2 x, D2 y) {
    F d = x.a - y.a; if (d > (1 << 24) || d < -(1 << 24)) return d < 0;
    E e = x.e + (H)-1 * y.e; D v = (D)d / (D)S, w = e.t[0].x < -400 ? 0 : ldexp((D)e.t[0].m, 2 * (int)e.t[0].x);
    if (d == 0) { NEED(e.t[0].m != 0, "tie"); trust(x.e, y.e, e); return e.t[0].m < 0; }
    NEED(fabs(v + w) > 1e-9 * fabs(v), "too close"); return v + w < 0;
}
static D val(D2 x) { return (D)x.a / (D)S; }
// one digit: a, run modulo M at the start of the frame, known powers of 3, place of e in the pool (0: far from the right end, not kept)
struct Dig { F a; uint32_t s; int16_t k; int32_t e; };
static vector<E> pool(1); static vector<int> spare;
static int put(const E& e) { int i; if (spare.empty()) { i = pool.size(); pool.push_back(e); } else { i = spare.back(); spare.pop_back(); pool[i] = e; } return i; }
static void drop(Dig& d) { if (d.e) spare.push_back(d.e); d.e = 0; }
static D2 get(const Dig& d) { return {d.a, pool[d.e]}; }
static void set(Dig& d, const D2& t) { d.a = t.a; if (d.e) pool[d.e] = t.e; }
static Dig make(const D2& t, i64 s, int k) { return {t.a, (uint32_t)s, (int16_t)k, put(t.e)}; }
static inline void less1(Dig& d, const D2& t) { if (d.a < TOP) d.a = sat(d.a - t.a); if (d.e) pool[d.e] = pool[d.e] + (H)-1 * t.e; }
static inline void scale(Dig& d, int f, const D2& t) { if (d.a < TOP) d.a = sat(f * d.a); if (d.e) pool[d.e] = (H)f * pool[d.e] + t.e; }
static vector<Dig> T; static long events = 0; static int lowk = 99; static long kinds[4]; static int topz = 1 << 30;
enum { END, GONE, LIMIT };
struct Res { D2 live; int how; int b; };
// x / 3 modulo M, where x is known modulo M: x = 0 mod 3.  Result right modulo 16 and modulo 3^16
static i64 div3(i64 x) {
    NEED(x % 3 == 0, "div3"); i64 q = x / 3;       // right mod 3^16 ; mod 16: x * 3^-1 = 11 x
    i64 want = (x % 16) * 11 % 16; for (int i = 0; i < 48 && q % 16 != want; i++) q += P3 / 3; NEED(q % 16 == want, "div3b"); return q % M;
}
static const i64* P;
// digits 2..FAR-1 are old and not touched while nothing happens there: WAIT cycles are still to be taken off, OLDMIN is their least time
static int FAR = 2; static i64 WAIT = 0; static F OLDMIN = 0;
static void flush(const D2& part) {
    for (int j = 2; j < FAR; j++) { if (WAIT) { if (T[j].a < TOP) T[j].a -= WAIT * S; T[j].s = md(T[j].s - mul(WAIT % M, P[j - 1])); } less1(T[j], part); }
    FAR = 2; WAIT = 0;
}
static void settle() { flush({0, {}}); FAR = max(2, (int)T.size() - 700); OLDMIN = TOP; for (int j = 2; j < FAR; j++) OLDMIN = min(OLDMIN, T[j].a); }
static Res evolve(int i, D2 limit, int depth, D2 before) {
    D2 el = {0, {}}; if (!depth) { if (FAR > 2 && OLDMIN - WAIT * S < limit.a + 2 * S) flush(el); i = FAR; }
    for (;;) {
        int n = T.size(), lo = depth ? i - 1 : i; bool last = depth && i - 1 == n - 1;
        D2 stop = limit - el; bool atfront = false;
        if (depth && !last && less2(get(T[i - 1]), stop)) { stop = get(T[i - 1]); atfront = true; }
        F b0 = TOP; for (int j = i; j < n - 1; j++) b0 = min(b0, T[j].a);
        int z = -1; if (b0 <= stop.a + S) for (int j = i; j < n - 1; j++) if (T[j].a <= b0 + (1 << 24) && (z < 0 || less2(get(T[j]), get(T[z])))) z = j;
        if (z < 0 || less2(stop, get(T[z]))) {
            for (int j = lo; j < n; j++) less1(T[j], stop);
            return {el + stop, atfront ? END : LIMIT, 0};
        }
        if (!depth && FAR > 2 && z < FAR + 8) { flush(el); i = lo = 2; }
        D2 tx = get(T[z]); i64 kk = T[z].s; int kn = T[z].k, m = kk % 16; el = el + tx; events++; if (z < n - 60) topz = min(topz, z);
        for (int j = lo; j < n; j++) less1(T[j], tx);
        if (m % 4 == 1) {
            kinds[0]++; i64 c = md(3 * kk - 1); D2 uz = u(z);
            drop(T[z]); for (int j = z + 1; j < n; j++) { Dig d = T[j]; scale(d, 4, uz); d.s = md(d.s - mul(c, P[j - 1 - z])); d.k = min<int>(d.k, kn + 1); T[j - 1] = d; }
            T.pop_back(); if (z - 1 >= lo) { set(T[z - 1], get(T[z - 1]) + 2 * u(z - 1)); T[z - 1].s = md(T[z - 1].s + 2); }
            continue;
        }
        NEED(m % 4 == 3, "even run"); NEED(z - 1 >= lo, "no left"); NEED(depth || !less2(limit - el, 16 * u(z)), "end of a cycle");
        D2 L = get(T[z - 1]), lim = over(3 * L, 16), live = {0, {}}; int extra = 0, gone = 0; bool three = kk == 3;
        for (int j = z + 1; j < n; j++) { T[j].s = md(T[j].s - mul(kk, P[j - z])); T[j].k = min<int>(T[j].k, kn); }
        Res r;
        for (;;) { r = evolve(z + 2, lim - live, depth + 1, live); live = live + r.live; if (r.how != GONE) break; m = (m + 4) % 16; extra += r.b; gone++; }
        n = T.size();
        if (r.how == END) {
            kinds[1]++; if (gone > 1) kinds[3]++; i64 N = T[z + 1].s; int Nk = T[z + 1].k; NEED(Nk >= 1, "run mod 3 not known"); lowk = min(lowk, Nk);
            int c3 = N % 3, K = 4 * gone - 11 + (int)md(4 * c3 - 4 * gone + 4 + 12 * gone) % 12;
            Dig& l = T[z - 1]; set(l, L - over(16 * live, 3) + over((10 + K + 3 * extra) * u(z - 1), 3)); l.s = md(l.s - div3(md(N - 10 - K)) + extra); l.k = min<int>(l.k, Nk - 1);
            i64 c = md(K + kk - 4 * N); D2 uz = K * u(z); int ck = min(kn, Nk);
            drop(T[z]); drop(T[z + 1]); for (int j = z + 2; j < n; j++) { Dig d = T[j]; scale(d, 16, uz); d.s = md(d.s + mul(c, P[j - z - 2])); d.k = min<int>(d.k, ck); T[j - 2] = d; }
            T.resize(n - 2);
        } else {
            kinds[2]++; NEED(!three, "run of exactly 3"); int a = m == 3 || m == 7 ? 8 : -40, b = a == 8 ? 4 : 0; a -= 12 * extra;
            i64 Ls = T[z - 1].s; i64 c0 = md(a / 4 + kk - 3 * Ls); D2 uz = a * u(z); int ck = min(kn, T[z - 1].k + 1);
            drop(T[z - 1]); drop(T[z]); for (int j = z + 1; j < n; j++) { Dig d = T[j]; scale(d, 16, uz); d.s = md(d.s + mul(c0, P[j - z - 1])); d.k = min<int>(d.k, ck); T[j - 2] = d; }
            T.resize(n - 2);
            if (z - 1 < i && depth) return {el, GONE, b};
            if (z - 2 >= lo) { set(T[z - 2], get(T[z - 2]) + b * u(z - 2)); T[z - 2].s = md(T[z - 2].s + b); }
        }
    }
}
static void cycle() {
    int n = T.size() - 1; set(T[n], get(T[n]) + 2 * u(n)); T[n].s = md(T[n].s + 2); T.push_back(make({0, {}}, 0, 17)); pw(n + 9); P = p4.data();
    evolve(2, {S, {}}, 0, {0, {}}); int m = T.size() - 1; if (FAR > 2) WAIT++;
    for (int j = FAR; j <= m; j++) T[j].s = md(T[j].s - P[j - 1]);
    set(T[m], -1 * get(T[m]) - u(m)); T[m].s = md(-(i64)T[m].s - 1);
}
static const i64 HOME = 4824757, KA = 15250103;
static bool home() {
    int n = T.size() - 1; if (T[n].a != 4608 * S) return false;
    if (T[n].s != md(mul(4608, pw(n - 1)) + HOME)) return false;
    if (FAR > 2 && OLDMIN - WAIT * S <= 45 * S) return false; for (int j = FAR; j < n; j++) if (T[j].a <= 45 * S) return false; return true;
}
int main(int c, char** v) {                        // timers START TARGET [every]
    FILE* f = fopen(v[1], "r"); char w[200]; long s; T.push_back(make({TOP, {}}, 0, 17)); T.push_back(make({TOP, {}}, 0, 17));
    while (fscanf(f, "%199s %ld", w, &s) == 2) { __float128 q = strtoflt128(w, 0) * (__float128)S; F a = q > (__float128)TOP ? TOP : (F)q; D r = a == TOP ? 0 : (D)(q - (__float128)a) / (D)S; D2 t = {a, {}}; if (r) t.e.t[0] = norm(r, 0); T.push_back(make(t, s, 17)); } fclose(f);
    i64 C = 0, target = atoll(v[2]); long merges = 0; bool quiet = c > 3;
    while (C < target) {
        // steady stretch: blocks of 14 cycles, each leaves one new digit
        int n = T.size() - 1; F lo = TOP; int who = 0; for (int j = 2; j < n; j++) if (T[j].a < lo) { lo = T[j].a; who = j; }
        i64 b = max((i64)0, min((i64)min(((lo - 25 * S) / (14 * S)), (F)1000), (i64)278));
        for (int j = 2; j < n; j++) { if (T[j].a < TOP) T[j].a -= 14 * b * S; T[j].s = md(T[j].s - mul(14 * b, pw(j - 1)));  }
        drop(T.back()); T.pop_back();
        for (i64 q = 0; q < b; q++) {              // run = (4^(j-1) * (11734 - 42 (b-1-q)) + KA) / 3
            int j = T.size(); i64 a = 11734 - 42 * (b - 1 - q); i64 num = 0;
            // modulo 3 M, so that the division is exact
            i64 M3 = 3 * M; i64 p = 1, bb = 4, e = j - 1; while (e) { if (e & 1) p = (i64)((unsigned __int128)p * bb % M3); bb = (i64)((unsigned __int128)bb * bb % M3); e >>= 1; }
            num = (i64)(((unsigned __int128)p * a + KA) % M3); NEED(num % 3 == 0, "birth"); T.push_back(make(D2{a * (S / 3), {}} + over((int)KA * u(j), 3), num / 3, 17));
        }
        n = T.size(); T.push_back(make(D2{4608 * S, {}} + (int)HOME * u(n), md(mul(4608, pw(n - 1)) + HOME), 17));
        C += 14 * b; int cy = 0; topz = 1 << 30;
        do { if (FAR == 2) { pw(T.size() + 9); P = p4.data(); settle(); } cycle(); cy++; NEED(cy < 100000, "no home"); } while (!home());
        flush({0, {}}); C += cy; merges++;
        if (!quiet || merges % atol(v[3]) == 0) printf("%ld %ld %d digits %zu first %d top %d known %d\n", merges, (long)C, cy, T.size(), who, topz, lowk), fflush(stdout);
    }
    if (c > 4) { f = fopen(v[4], "w"); for (size_t j = 2; j < T.size(); j++) fprintf(f, "%.17g %ld %d\n", val(get(T[j])), (long)T[j].s, T[j].k); fclose(f); }
    printf("cycle %ld merges %ld digits %zu events %ld (kinds %ld %ld %ld, replaced twice %ld)\n", (long)C, merges, T.size(), events, kinds[0], kinds[1], kinds[2], kinds[3]);
}
