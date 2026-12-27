// Direct simulation for py/walls.py.  Table 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD, any start state.
//   g++ -O2 -shared -fPIC -o visit.so visit.cpp      (py/walls.py builds and loads it)
// A visit is the moment the head stands in F on a new leftmost cell.  The tape is then the word
//   F> 0 1 (10)^a0 s1 (10)^a1 ... sn (10)^an 0^inf      with one-cell walls s_i in {0, 1}.
#include <algorithm>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
static const char *TABLE = "1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD";
static const ll SIZE = 1 << 25;
static vector<char> tape(SIZE);  // all 0 between calls
static int W[6][2], D[6][2], N[6][2];
static void load() {
    for (int q = 0; q < 6; q++) for (int b = 0; b < 2; b++) {
        const char *p = TABLE + q * 7 + b * 3;
        N[q][b] = p[0] == '-' ? -1 : p[2] - 'A'; W[q][b] = p[0] - '0'; D[q][b] = p[1] == 'R' ? 1 : -1;
    }
}
// reads the word at lo into a, s; returns n, or -3 if the tape is not of this form
static int read(ll lo, ll hi, ll *a, int *s) {
    if (tape[lo] || !tape[lo + 1]) return -3;
    while (hi > lo && !tape[hi]) hi--;
    ll p = lo + 2, k = 0;
    int n = 0;
    while (p <= hi) {
        if (tape[p] && !tape[p + 1]) { k++; p += 2; }
        else { a[n++] = k; s[n] = tape[p++]; k = 0; }
    }
    a[n] = k;
    return n;
}
// one visit from the word (a, s) to the next; writes it back; returns the new n, or -1 for a halt; steps in *t
extern "C" int visit(int n, ll *a, int *s, ll *t) {
    load();
    ll lo = 1 << 20, h = lo, p = lo;
    tape[p++] = 0; tape[p++] = 1;
    for (int i = 0; i <= n; i++) {
        if (i) tape[p++] = s[i];
        for (ll k = 0; k < a[i]; k++) { tape[p++] = 1; tape[p++] = 0; }
    }
    ll hi = p, i = 0;
    int q = 5, r;
    for (;; i++) {
        int b = tape[h];
        if (N[q][b] < 0) { r = -1; break; }
        tape[h] = W[q][b]; h += D[q][b]; q = N[q][b]; hi = max(hi, h);
        if (h < lo) { lo = h; if (q == 5) { i++; r = read(lo, hi, a, s); break; } }
    }
    *t = i;
    fill(tape.begin() + lo - 2, tape.begin() + hi + 3, 0);
    return r;
}
// the run from blank tape in `state`: words at visits number 1 .. most; each as "steps a0 s1 a1 ...", one per line
extern "C" const char *blank(char state, ll steps, ll most) {
    static string out;
    load(); out.clear();
    ll lo = SIZE / 2, h = lo, hi = lo, v = 0;
    vector<ll> a(4096); vector<int> s(4096);
    int q = state - 'A';
    for (ll i = 0; i < steps && v < most; i++) {
        int b = tape[h];
        if (N[q][b] < 0) { out += "HALT " + to_string(i); break; }
        tape[h] = W[q][b]; h += D[q][b]; q = N[q][b]; hi = max(hi, h);
        if (h < lo) {
            lo = h;
            if (q == 5) {
                int n = read(lo, hi, a.data(), s.data());
                v++; out += to_string(i + 1);
                if (n < 0) out += " other";
                else { out += " " + to_string(a[0]); for (int j = 1; j <= n; j++) out += " " + to_string(s[j]) + " " + to_string(a[j]); }
                out += "\n";
            }
        }
    }
    fill(tape.begin() + lo - 2, tape.begin() + hi + 3, 0);
    return out.c_str();
}
