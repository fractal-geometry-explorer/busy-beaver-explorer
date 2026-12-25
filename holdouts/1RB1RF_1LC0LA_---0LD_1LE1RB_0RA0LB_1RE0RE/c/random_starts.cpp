// How often does 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE halt from random tapes of the shape its own run has?
//
// A start is  0^inf q> x^n1 s x^n2 s ... x^nk 101 0^inf  with x = 101110, s = 10100, q one of E, A, D reading the
// blank cell left of the word, k uniform in 3..8 and each n log-uniform in 1..60 (rounded down).  Each start is run
// with tools/c/rleaccel.cpp (blocks of 6 with a back symbol, proved cycle jumps) to 10^TARGET steps or to its halt.
//
// The sign: the word 00100 wholly on one side of the head, looked for after every macro step in the three runs (two
// copies each) next to the head on both sides plus the carried block.
//
// Different starts often lead to the same tape, so runs are not independent.  At every left end visit with more than
// 2000 cells the whole tape (cells from first to last 1, whatever their position) and the state are hashed modulo
// 2^61 - 1; a run that meets a hash already seen is dropped there ("merged") and what follows is counted once.
//
// build: g++ -O2 -std=c++17 -w -I ../../../tools/c random_starts.cpp -o random_starts
// usage: random_starts TRIALS SEED [TARGET (default 60, at most 60)]
//        random_starts one STATE n1,n2,...            one start: prints the exact halt step if below 2^64
// output: SIGN / HALT / OTHER lines, one KEY line per run at its first left end visit with over 10^6 cells (to compare
//         the runs of different seeds), then for each decade of steps the distinct runs that entered it.
#define main rleaccel_main
#include "rleaccel.cpp"
#undef main
#include <random>
#include <map>

static const uint64_t P = (1ULL << 61) - 1, B = 0x1234567890ABCDEULL;
static uint64_t mul(uint64_t a, uint64_t b) { u128 t = (u128)a * b; uint64_t r = (uint64_t)(t & P) + (uint64_t)(t >> 61); return r >= P ? r - P : r; }
static uint64_t add(uint64_t a, uint64_t b) { uint64_t r = a + b; return r >= P ? r - P : r; }
struct Word { uint64_t h, pw; };            // h = sum of cell_i B^i, pw = B^length
static Word cat(Word a, Word b) { return Word{add(a.h, mul(a.pw, b.h)), mul(a.pw, b.pw)}; }
static Word rep(Word a, i128 n) { Word r{0, 1}; for (; n; n >>= 1, a = cat(a, a)) if (n & 1) r = cat(r, a); return r; }
static Word cells(int v, int from, int to) { Word r{0, 1}; for (int i = from; i < to; i++) r = cat(r, Word{(uint64_t)(v >> (5 - i) & 1), B}); return r; }

// hash and length of the tape at a left end visit (everything right of the head), without the blanks at both ends
static uint64_t tape_key(const Sim &s, i128 &len) {
    vector<Run> w; w.push_back(Run{s.q & 63, 1});
    for (size_t i = s.R.size(); i-- > 1;) w.push_back(s.R[i]);
    while (!w.empty() && w.back().sym == 0) w.pop_back();
    size_t a = 0; while (a < w.size() && w[a].sym == 0) a++;
    len = 0; Word h{0, 1};
    for (size_t i = a; i < w.size(); i++) {
        i128 n = w[i].cnt; int v = w[i].sym, f = i == a ? __builtin_clz(v) - 26 : 0, t = i + 1 == w.size() ? 6 - __builtin_ctz(v) : 6;
        if (n == 1) { h = cat(h, cells(v, f, t)); len += t - f; continue; }
        h = cat(h, cells(v, f, 6)); h = cat(h, rep(cells(v, 0, 6), n - 2)); h = cat(h, cells(v, 0, t)); len += 6 * n - f - (6 - t);
    }
    return h.h * 6 + s.base_state();        // modulo 2^64; the state is E, A or D
}
static bool sign(const Sim &s) {
    char w[128]; int m = 0;
    auto put = [&](int v, int n) { while (n--) for (int i = 5; i >= 0; i--) w[m++] = '0' + (v >> i & 1); };
    int nl = s.L.size(), nr = s.R.size();
    for (int i = max(1, nl - 3); i < nl; i++) put(s.L[i].sym, s.L[i].cnt >= 2 ? 2 : 1);
    if (s.d == 1) put(s.q & 63, 1);
    w[m++] = '|';
    if (s.d != 1) put(s.q & 63, 1);
    for (int i = nr - 1; i >= max(1, nr - 3); i--) put(s.R[i].sym, s.R[i].cnt >= 2 ? 2 : 1);
    w[m] = 0;
    return strstr(w, "00100") != 0;
}
static void start(Sim &s, char q0, const vector<int> &n) {
    string t = "0";
    for (size_t i = 0; i < n.size(); i++) { for (int j = 0; j < n[i]; j++) t += "101110"; t += i + 1 < n.size() ? "10100" : "101"; }
    while (t.size() % 6) t += '0';
    s.L.assign(1, Run{0, INF}); s.R.assign(1, Run{0, INF});
    for (size_t i = t.size(); i; i -= 6) {
        int v = stoi(t.substr(i - 6, 6), 0, 2);
        if (s.R.size() > 1 && s.R.back().sym == v) s.R.back().cnt++; else s.R.push_back(Run{v, 1});
    }
    s.q = (q0 - 'A') << 6; s.d = 1; s.steps = U256(); s.nmacro = 0; s.halted = 0; s.nonhalt = 0; s.overflow_ = false; s.past.clear();
}

int main(int argc, char **argv) {
    parse("1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE");
    Sim s(6, 1);
    if (argc > 3 && !strcmp(argv[1], "one")) {
        vector<int> n; for (char *p = strtok(argv[3], ","); p; p = strtok(0, ",")) n.push_back(atoi(p));
        start(s, argv[2][0], n);
        while (s.live() && s.nmacro < 10000000 && log10(s.steps.dbl() + 1) < 60) s.run(s.nmacro + 1);
        printf("%s, macro step %llu, step %llu (log10 %.3f)\n", s.halted ? "HALT" : "no halt", (unsigned long long)s.nmacro, (unsigned long long)s.steps.w[0], log10(s.steps.dbl() + 1));
        return 0;
    }
    int trials = atoi(argv[1]); mt19937_64 rng(atoi(argv[2])); double target = argc > 3 ? atof(argv[3]) : 60;
    unordered_set<uint64_t> seen; map<int, long> entered, merged, signs; int halts = 0, other = 0;
    for (int t = 0; t < trials; t++) {
        vector<int> n(3 + rng() % 6);
        for (int &x : n) x = (int)exp(log(60.0) * ((rng() >> 11) * 0x1p-53));
        char q0 = "EAD"[rng() % 3];
        string name(1, q0); for (int x : n) name += " " + to_string(x);
        start(s, q0, n);
        double lg = 0, first = -1, last = -1; bool mg = false, key = false;
        while (s.live() && lg < target && s.nmacro < 3000000) {
            s.run(s.nmacro + 1); lg = log10(s.steps.dbl() + 1);
            if (sign(s)) { if (first < 0) first = lg; if (lg - last > 0.05) signs[(int)lg]++; last = lg; }
            if (s.live() && s.d == -1 && s.L.size() == 1) {
                i128 len; uint64_t h = tape_key(s, len);
                if (len > 2000 && !seen.insert(h).second) { mg = true; break; }
                if (len > 1000000 && !key) { key = true; printf("KEY %016llx %d\n", (unsigned long long)h, t); }
            }
        }
        for (int d = 0; d <= lg; d++) entered[d]++;
        if (mg) merged[(int)lg]++;
        if (first >= 0) printf("SIGN first 10^%.2f last 10^%.2f %s at 10^%.2f trial %d start %s\n", first, last, s.halted ? "HALT" : mg ? "merged" : "no halt", lg, t, name.c_str());
        if (s.halted) { halts++; printf("HALT 10^%.3f macro %llu trial %d sign %s start %s\n", lg, (unsigned long long)s.nmacro, t, first >= 0 ? "yes" : "no", name.c_str()); }
        else if (!mg && lg < target) { other++; printf("OTHER 10^%.2f %s trial %d start %s\n", lg, s.nonhalt ? s.nonhalt : "-", t, name.c_str()); }
        if (t % 100 == 0) fflush(stdout);
    }
    printf("trials %d halts %d other %d\n", trials, halts, other);
    for (auto &x : entered) printf("decade %d entered %ld merged %ld signs %ld\n", x.first, x.second, merged[x.first], signs[x.first]);
}
