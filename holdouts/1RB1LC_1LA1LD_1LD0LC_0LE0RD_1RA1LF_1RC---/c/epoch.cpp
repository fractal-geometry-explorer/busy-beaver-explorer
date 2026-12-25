// One epoch of the table 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---, by direct simulation, on a tape given in words.
//   g++ -O2 -shared -fPIC -o epoch.so epoch.cpp      (py/stackmap.py builds and loads it)
// epoch(words, state, limit) puts the words on a blank tape, starts at their first cell and stops at the next epoch
// start: state D on a new leftmost cell with 0 q 0 S p^3 S (r-type) or 0 q 0 p S (S-type) to the right, then a q or r.
// Words: q = 10000, p = 10110, S = 1011, r = 1000, single cells 0 and 1; w^n repeats w.
// Returns "<words> | <steps>", "HALT <steps>", "LIMIT" or "SPACE".
#include <cstring>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
static const char *TABLE = "1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---";
static const ll HALF = 1 << 21;
static vector<char> tape(2 * HALF);  // all 0 between calls
static string result;

static bool at(ll p, const char *w) {
    for (; *w; w++, p++) if (tape[p] != *w - '0') return false;
    return true;
}
static string words(ll lo, ll hi) {
    string out, last;
    ll n = 0;
    auto flush = [&] { if (n) { out += last; if (n > 1) out += "^" + to_string(n); out += ' '; } n = 0; };
    for (ll p = lo; p <= hi;) {
        string w = at(p, "10000") ? "q" : at(p, "10110") ? "p" : at(p, "1011") ? "S" : at(p, "1000") ? "r"
                   : tape[p] ? "1" : "0";
        if (w != last) { flush(); last = w; }
        n++;
        p += w == "q" || w == "p" ? 5 : w == "S" || w == "r" ? 4 : 1;
    }
    flush();
    return out;
}
extern "C" const char *epoch(const char *line, char state, double limit) {
    int W[6][2], D[6][2], N[6][2];
    for (int s = 0; s < 6; s++) for (int b = 0; b < 2; b++) {
        const char *t = TABLE + s * 7 + b * 3;
        N[s][b] = t[0] == '-' ? -1 : t[2] - 'A'; W[s][b] = t[0] - '0'; D[s][b] = t[1] == 'R' ? 1 : -1;
    }
    stringstream in(line);
    string t, x;
    while (in >> t) {
        auto k = t.find('^');
        ll n = k == string::npos ? 1 : stoll(t.substr(k + 1));
        string w = t.substr(0, k);
        w = w == "q" ? "10000" : w == "p" ? "10110" : w == "S" ? "1011" : w == "r" ? "1000" : w;
        while (n-- > 0) x += w;
    }
    ll h = HALF + HALF / 2, lo = h, hi = h + (ll)x.size() - 1;
    if (hi > 2 * HALF - 9) return "SPACE";
    for (size_t i = 0; i < x.size(); i++) tape[h + i] = x[i] - '0';
    int q = state - 'A';
    result = "LIMIT";
    for (ll i = 0; i < (ll)limit; i++) {
        int b = tape[h];
        if (N[q][b] < 0) { result = "HALT " + to_string(i); break; }
        tape[h] = W[q][b]; h += D[q][b]; q = N[q][b];
        if (h > hi) hi = h;
        if (h < 9 || h > 2 * HALF - 9) { result = "SPACE"; break; }
        if (h < lo) {
            lo = h;
            if (q == 3 && (at(lo, "0100000" "1011" "101101011010110" "1011" "1000") ||
                           at(lo, "0100000" "10110" "1011" "1000"))) {
                result = words(lo, hi) + "| " + to_string(i + 1);
                break;
            }
        }
    }
    ll a = max(0LL, lo - 2), e = min(2 * HALF, hi + 3);
    memset(&tape[a], 0, e - a);
    return result.c_str();
}
