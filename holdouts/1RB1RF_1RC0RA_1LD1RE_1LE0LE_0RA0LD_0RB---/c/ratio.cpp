// V/S of a reset tape, for the table 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---.
//
// A clean reset tape is  0 A> (10)^n  and a list of digits (width w_i, value d_i in 0,1,2), low digit first with w_0 = 0
// and d_0 = 0, the last digit (the top) of value 2 and any width. For the digits below the top put
//     V_i = sum of d_j 3^j for j <= i,     S_i = n + sum of w_j 3^j for j < i.
// The ratio of the tape is the largest V_i / S_i over the digits i with d_i > 0 (0 if there is none).
//
//   ratio SEED SECONDS NMAX DIGITS CMAX RESETS [NMIN]
// draws random clean tapes with ratio at most CMAX, follows each for RESETS reset sweeps (many ticks at once,
// fastcfg.cpp) and prints, per range of the starting ratio, how many halt and the smallest ratio that halted, then for
// each later reset how many clean tapes have a ratio above 1.
#define main fastcfg_main
#include "fastcfg.cpp"
#undef main
#define S_next(s, a) (::S[s][a])
#include <cmath>
#include <ctime>
#include <map>
#include <random>
#include <string>

struct Digit { ll w; int d; };
typedef std::vector<Digit> Tail;

// Reads the tape at a reset sweep; false if it is not clean.
static bool read_clean(const Stack &R, ll &n, Tail &o) {
    std::vector<int> cells;                   // cells after the first long sea; long seas stay as -k-1
    int i = (int)R.v.size() - 1;
    if (i < 1 || R.v[i] != 1) return false;
    n = 1; i--;
    if (R.v[i] >= 2) n = R.v[i--];
    if (i < 0 || R.v[i] >= 2) return false;
    i--;                                      // the last 0 of (10)^n
    o.clear();
    int half = 0;                             // 1: a 1 is left over from a pair 01
    ll block = 0;                             // pairs 01 left in the current block
    auto cell = [&]() -> int {
        if (half) { half = 0; return 1; }
        if (block) { block--; half = 1; return 0; }
        if (i < 0) return 0;
        if (R.v[i] < 2) return (int)R.v[i--];
        block = R.v[i--] - 2; half = 1; return 0;
    };
    auto blank = [&]() { if (half || block) return false; for (int j = i; j >= 0; j--) if (R.v[j]) return false; return true; };
    while (!blank()) {
        ll w = 0; int a, b;
        for (;;) {
            if (!half && block) { w += block; block = 0; continue; }
            if (!half && i >= 0 && R.v[i] >= 2) { w += R.v[i--] - 1; continue; }
            if (blank()) return false;        // a loose sea at the top
            a = cell(); if (a) return false;  // a skipped cell
            b = cell(); if (!b) break;
            w++;
        }
        a = cell(); b = cell();
        if (!a && !b) return false;           // the half-done digit
        o.push_back({w, a ? (b ? 1 : 2) : 0});
    }
    return !o.empty() && o.back().d == 2;
}

static double ratio(ll n, const Tail &o) {
    long double S = n, V = 0, q = 1, best = 0;
    for (size_t i = 0; i + 1 < o.size(); i++, q *= 3) {
        V += o[i].d * q;
        if (o[i].d && V / S > best) best = V / S;
        S += o[i].w * q;
    }
    return (double)best;
}

static std::string show(ll n, const Tail &o) {
    std::string s = std::to_string(n) + ":";
    for (auto &x : o) s += " " + std::to_string(x.w) + "abc"[x.d];
    return s;
}

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "ratio SEED SECONDS NMAX DIGITS CMAX RESETS [NMIN]\n"); return 1; }
    std::mt19937_64 g(atoi(argv[1]));
    double seconds = atof(argv[2]), nmax = atof(argv[3]), cmax = atof(argv[5]);
    int digits = atoi(argv[4]); ll resets = atoll(argv[6]), nmin = argc > 7 ? atoll(argv[7]) : 4;
    auto U = [&]() { return (g() >> 11) * 0x1p-53; };
    struct Bin { ll tapes = 0, halts = 0; double low = 1e9; std::string ex; };
    std::map<int, Bin> bins;
    std::vector<ll> clean(resets + 1), above(resets + 1); std::vector<double> top(resets + 1);
    static const int widths[] = {0, 1, 1, 2, 3, 9, 30};
    ll cut = 0;
    for (time_t t0 = time(0); difftime(time(0), t0) < seconds;) for (int rep = 0; rep < 50; rep++) {
        ll n = nmin + (ll)exp(U() * log(nmax)) - 1;
        int k = 1 + g() % digits, wm = widths[g() % 7];
        double target = cmax * (U() < .6 ? 1 : U()), pz = U(), pm = U(), S = n, V = 0, q = 1;
        Tail o;
        for (int j = 0; j < k; j++, q *= 3) {
            ll w = j == 0 || U() < pz ? 0 : g() % (wm + 1);
            int m = 0;
            if (j) while (m < 2 && V + (m + 1) * q <= target * S) m++;
            int d = U() < pm ? m : g() % (m + 1);
            V += d * q; S += w * q; o.push_back({w, d});
        }
        o.push_back({(ll)(g() % 2 ? 0 : g() % 4), 2});
        double r = ratio(n, o);
        Stack L, R;
        for (int i = k; i >= 0; i--) {
            R.pushbit(o[i].d != 2); R.pushbit(o[i].d != 0); R.pushbit(0); R.pushbit(0);
            if (o[i].w) R.pushblock(o[i].w);
        }
        R.pushbit(0); if (n > 1) R.pushblock(n - 1);
        int cur = 1, s = 0; ll steps = 0, ticks = 0, nr = 0; bool halted = false;
        for (;;) {
            if (S_next(s, cur) < 0) { halted = true; break; }
            if (s == 4 && cur == 0) {
                bool zero = true;
                for (ll x : L.v) if (x) { zero = false; break; }
                if (zero) {
                    L.v.clear(); nr++;
                    ll n2; Tail o2;
                    if (read_clean(R, n2, o2)) {
                        double r2 = ratio(n2, o2);
                        clean[nr]++; above[nr] += r2 > 1; if (r2 > top[nr]) top[nr] = r2;
                    }
                    if (nr >= resets) break;
                    if (steps > 20000000) { cut++; break; }
                }
                big cost = 0;
                if (bulkticks(L, R, ticks, cost) > 0) continue;
            }
            int w = ::W[s][cur], d = Dm[s][cur]; s = S_next(s, cur); steps++;
            if (d > 0) {
                L.pushbit(w);
                if (s == 0) while (R.topblock()) { ll q = R.v.back() - 1; R.v.pop_back(); L.pushblock(q); }
                cur = R.pop();
            } else {
                R.pushbit(w);
                if (s == 3) while (L.topblock()) { ll q = L.v.back() - 1; L.v.pop_back(); R.pushblock(q); }
                cur = L.pop();
            }
        }
        Bin &b = bins[(int)(r * 10)];
        b.tapes++;
        if (halted) { b.halts++; if (r < b.low) { b.low = r; b.ex = show(n, o); } }
    }
    for (auto &x : bins) {
        printf("ratio %.1f to %.1f: %lld tapes, %lld halt", x.first / 10., (x.first + 1) / 10., x.second.tapes, x.second.halts);
        if (x.second.halts) printf(", lowest %.4f  %s", x.second.low, x.second.ex.c_str());
        puts("");
    }
    printf("not followed to the end: %lld\nclean tapes above ratio 1, by reset:", cut);
    for (ll i = 1; i <= resets; i++) if (above[i]) printf(" %lld: %lld of %lld (up to %.2f)", i, above[i], clean[i], top[i]);
    ll c = 0; for (ll x : clean) c += x;
    printf("\nclean tapes seen: %lld\n", c);
}
