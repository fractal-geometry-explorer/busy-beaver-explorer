// One condition at the start of a round for the table 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---.
//
// A round starts when E reads a 0, all cells to the left are 0 and the cell to the right is 1. The right side is then read as
//   1, digits from the head outwards, each with a sea (01)^w before it: 0001 (0), 0011 (1), 0010 (2), and a short digit 000 (m).
// A tape is in the set if
//   the digits are zeros, then at most one m with w >= 1 before it, then digits 0, 1, 2 (none of them if there is no m), and the top digit is 2;
//   with G = w_0 / 3^k + ... + w_(k-1) / 3 + w_k for m at place k, every digit 1 or 2 at place k + 1 + j below the top has G >= 3^(j+1).
//
//   roundset SEED TAPES SEAMAX   draws random tapes of the set, runs each until a round starts in the set again, reports halts
//   roundset orbit STEPS         runs from the blank tape (state A): the first round start in the set, and how many later ones are
//   roundset tight LENGTH WIDTH PRE   all tapes with PRE zeros, m, LENGTH digits (not all 0) with seas up to WIDTH and the top 2, and the
//                                least G the inequality allows, all of it on the first digit (and one pair before m if PRE > 0)
//   roundset loose SEED TAPES SEAMAX   the same as the first, with digits that break the inequality: how many halt
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>
typedef long long ll;
static const char *TABLE[6] = {"1RB1RF", "1RC0RA", "1LD1RE", "1LE0LE", "0RA0LD", "0RB---"};
struct Digit { ll w; char d; };

// Reads the right side; false if it is not a list of the digits 0, 1, 2, m with top digit 2.
static bool read_list(const std::string &R, std::vector<Digit> &o) {
    o.clear();
    size_t n = R.size();
    while (n && R[n - 1] == '0') n--;
    auto at = [&](size_t i) { return i < n ? R[i] : '0'; };
    if (at(0) != '1') return false;
    ll w = 0;
    for (size_t i = 1; i < n;) {
        if (at(i) == '1') return false;
        if (at(i + 1) == '1') { w++; i += 2; continue; }
        char y = at(i + 2), z = at(i + 3), d = y == '0' ? (z == '1' ? '0' : 'm') : z == '1' ? '1' : '2';
        o.push_back({w, d});
        w = 0; i += d == 'm' ? 3 : 4;
    }
    return !w && !o.empty() && o.back().d == '2';
}

static bool in_set(const std::vector<Digit> &o, bool inequality = true) {
    int n = o.size(), k = -1;
    double G = 0, need = 3;
    for (int i = 0; i + 1 < n; i++) {
        if (k < 0) G = G / 3 + o[i].w;
        if (o[i].d == 'm') { if (k >= 0 || !o[i].w) return false; k = i; continue; }
        if (o[i].d != '0' && (k < 0 || (inequality && G < need - 1e-9))) return false;
        if (k >= 0) need *= 3;
    }
    return true;
}

struct Tape {
    std::string l, r;                                        // both with the cell next to the head last
    char a = '0'; int s; ll ones = 0;                        // ones on the left
    // Runs to the next start of a round: 0, or 1 if it halts, 2 if the steps run out.
    int round(ll &steps) {
        for (bool first = true; steps > 0; first = false, steps--) {
            if (!first && s == 4 && a == '0' && !ones && !r.empty() && r.back() == '1') return 0;
            const char *x = TABLE[s] + (a == '0' ? 0 : 3);
            if (x[0] == '-') return 1;
            s = x[2] - 'A';
            bool right = x[1] == 'R';
            std::string &to = right ? l : r, &from = right ? r : l;
            to.push_back(x[0]);
            if (from.empty()) a = '0'; else { a = from.back(); from.pop_back(); }
            if (right) ones += x[0] == '1'; else ones -= a == '1';
        }
        return 2;
    }
    bool good(std::vector<Digit> &o) { return read_list(std::string(r.rbegin(), r.rend()), o) && in_set(o); }
};

static void add(std::string &R, ll w, int d) { for (; w > 0; w--) R += "01"; R += d == 0 ? "0001" : d == 1 ? "0011" : d == 2 ? "0010" : "000"; }

static void tight(int length, int width, int pre) {
    std::vector<Digit> o;
    ll total = width + 1, tapes = 0, halts = 0, cut = 0;
    std::map<int, ll> rounds;
    for (int i = 0; i < length; i++) total *= 3 * (width + 1);
    for (ll x = 0; x < total; x++) {
        ll y = x, G = 0, q = 1;
        std::string tail, R = "1";
        for (int i = 0; i < length; i++) {
            int w = y % (width + 1), d = y / (width + 1) % 3;
            y /= 3 * (width + 1); q *= 3;
            if (d) G = q;
            add(tail, w, d);
        }
        if (!G) continue;
        add(tail, y, 2);
        if (pre) { q = 1; for (int i = 0; i < pre; i++) q *= 3; add(R, (G - 1) * q, 0); for (int i = 1; i < pre; i++) add(R, 0, 0); add(R, 1, 3); }
        else add(R, G, 3);
        R += tail;
        if (!read_list(R, o) || !in_set(o)) { puts("not in the set"); continue; }
        tapes++;
        Tape t; t.s = 4; t.r.assign(R.rbegin(), R.rend());
        ll steps = 200000000;
        for (int j = 1;; j++) {
            int end = t.round(steps);
            if (end) { (end == 1 ? halts : cut)++; break; }
            if (t.good(o)) { rounds[j]++; break; }
        }
    }
    printf("%lld tapes: %lld halt, %lld cut off; rounds until in the set again:", tapes, halts, cut);
    for (auto &x : rounds) printf(" %d: %lld", x.first, x.second);
    puts("");
}

int main(int argc, char **argv) {
    std::vector<Digit> o;
    if (argc == 5 && !strcmp(argv[1], "tight")) { tight(atoi(argv[2]), atoi(argv[3]), atoi(argv[4])); return 0; }
    if (argc == 3 && !strcmp(argv[1], "orbit")) {
        Tape t; t.s = 0;
        ll steps = atoll(argv[2]), all = steps, first = -1, in = 0, out = 0; int end;
        while (!(end = t.round(steps))) { if (t.good(o)) { in++; if (first < 0) first = all - steps; } else if (first >= 0) out++; }
        printf("first round in the set starts at step %lld; from there %lld rounds in the set, %lld not; %s\n", first, in, out, end == 1 ? "HALT" : "no halt");
        return 0;
    }
    bool loose = argc == 5 && !strcmp(argv[1], "loose");
    if (loose) argv++;
    else if (argc != 4) { fprintf(stderr, "roundset SEED TAPES SEAMAX | roundset loose SEED TAPES SEAMAX | roundset orbit STEPS\n"); return 1; }
    std::mt19937_64 g(atoi(argv[1]));
    ll tapes = atoll(argv[2]), made = 0, with_m = 0, nonzero = 0, halts = 0, cut = 0; int seamax = atoi(argv[3]);
    std::map<int, ll> rounds;
    auto U = [&](int n) { return (int)(g() % n); };
    while (made < tapes) {
        static const int width[] = {0, 0, 0, 1, 1, 2, 3, 5, 9, 20};
        int n = 1 + U(8), k = U(n + 1);
        std::string R = "1", digits;
        for (int i = 0; i < n; i++) {
            char d = i == n - 1 ? '2' : i < k ? '0' : i == k ? 'm' : "012"[U(3)];
            for (int w = i ? width[U(10)] : 1 + U(U(3) ? 40 : seamax); w > 0; w--) R += "01";
            R += d == '0' ? "0001" : d == '1' ? "0011" : d == '2' ? "0010" : "000";
            digits += d;
        }
        if (!read_list(R, o) || o.size() != digits.size() || in_set(o) == loose || !in_set(o, false)) continue;
        made++; with_m += k < n - 1;
        nonzero += digits.substr(0, n - 1).find_first_of("12") != std::string::npos;
        Tape t; t.s = 4; t.r.assign(R.rbegin(), R.rend());
        ll steps = 200000000;
        for (int j = 1;; j++) {
            int end = t.round(steps);
            if (end) { (end == 1 ? halts : cut)++; if (!loose) printf("%s: %s\n", end == 1 ? "halt" : "cut off", R.c_str()); break; }
            if (t.good(o)) { rounds[j]++; break; }
        }
    }
    printf("%lld tapes, %lld with m, %lld with a digit 1 or 2 below the top: %lld halt, %lld cut off; rounds until in the set again:", made, with_m, nonzero, halts, cut);
    for (auto &x : rounds) printf(" %d: %lld", x.first, x.second);
    puts("");
}
