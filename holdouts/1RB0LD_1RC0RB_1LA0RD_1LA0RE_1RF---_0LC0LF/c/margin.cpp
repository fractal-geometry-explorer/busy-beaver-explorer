// How far can the defect lower the margin?  Search, not a proof.  See README, "The front of the tape".
//
// Model: the round tape is  P  followed by the endless regular far end I O O O I O O O ...; the defect enters P with
// unlimited visits (on the real tape 2^m of them), kept as -d, d = the visits already used, counted at the current word.
// Height of a position: doublers minus digits in front of it. A round lifts every position the defect has not reached by 4.
// Floor: the lowest height between the front and the first position from which the far end is regular.
//
//   ./margin all LEN            every P of LEN words, all 4 phases of the far end: largest fall of the floor after N rounds
//   ./margin climb LEN SEC SEED OBJ   hill climbing on P of LEN words for the OBJ-th N
//   ./margin repeat LEN REPS    every word of LEN letters repeated REPS times, behind every word of up to 2 letters
//   ./margin run WORDS PHASE R  the tape after R rounds from P = WORDS (for the comparison with py/defect.py)
// build: g++ -O2 -o margin c/margin.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <bits/stdc++.h>
using namespace std;
typedef vector<signed char> V;                       // 0 = O, 1 = I, 2 = L
typedef mpz_class Z;
struct Tape { V w; long off = 0, ph = 0; };           // off: words already in the lead; far end: I at positions = ph mod 4
static const int NS[] = {10, 20, 30, 40, 60, 80, 120}, NN = 7;

static bool far(const Tape& t, long i) { return ((t.off + i - t.ph) & 3) == 0; }
static int get(Tape& t, size_t i) { while (i >= t.w.size()) t.w.push_back(far(t, t.w.size())); return t.w[i]; }
static int dig(int v, Z& d) { Z n = v - d; int r = mpz_odd_p(n.get_mpz_t()) ? 1 : 0; mpz_fdiv_q_2exp(n.get_mpz_t(), n.get_mpz_t(), 1); d = -n; return r; }

static void round_(Tape& t) {
    Z d = 0; size_t i = 0; bool x = true;
    for (;;) {
        int u = get(t, i);
        if (u == 0) { d += 1; t.w[i++] = dig(0, d); }
        else if (x && u == 1) { t.w[i++] = 2; d = 2 * d + 1; x = false; }
        else if (x) { d *= 2; i++; }
        else if (u == 2) { d += 1; t.w[i] = 0; x = true; }
        else {
            int u2 = get(t, i + 1); d += 1; t.w[i] = dig(0, d);
            if (u2 == 0) { t.w[i + 1] = 2; d = 2 * d - 2; i += 2; break; }
            t.w[i + 1] = dig(1, d); i += 2;
            if (u2 == 1) d -= 1; else { d -= 2; x = true; }
        }
    }
    for (; i < t.w.size() || d != 0; i++) { int u = get(t, i); if (u == 2) d *= 2; else t.w[i] = dig(u, d); }
    size_t k = 0; while (k < t.w.size() && t.w[k] == 2) k++;
    t.w.erase(t.w.begin(), t.w.begin() + k); t.off += k;
}

static vector<long> falls(const V& P, int ph) {
    Tape t; t.w = P; t.ph = P.size() + ph;
    long H = 0, low = 0; for (int c : P) { H += c == 2 ? 1 : -1; low = min(low, H); }
    vector<long> o; int a = 0;
    for (int k = 1; k <= NS[NN - 1]; k++) {
        round_(t);
        if (k != NS[a]) continue;
        a++;
        long q = t.w.size(); while (q > 0 && t.w[q - 1] == far(t, q - 1)) q--;
        long h = H + 4 * k - (t.off + q - (long)P.size()), m = h;
        for (long i = q - 1; i >= 0; i--) { h -= t.w[i] == 2 ? 1 : -1; m = min(m, h); }
        o.push_back(low - m);
    }
    return o;
}

int main(int c, char** v) {
    if (c < 3) return 1;
    string mode = v[1];
    if (mode == "run") {
        Tape t; for (char* p = v[2]; *p; p++) t.w.push_back(*p == 'O' ? 0 : *p == 'I' ? 1 : 2);
        t.ph = t.w.size() + atoi(v[3]); for (int k = atoi(v[4]); k--;) round_(t);
        printf("%ld ", t.off); get(t, t.w.size() + 4 * atoi(v[4]) + 40); for (int x : t.w) putchar("OIL"[x]); puts(""); return 0;
    }
    int len = atoi(v[2]); vector<long> best(NN, LONG_MIN); vector<string> at(NN);
    auto rep = [&](const V& P, int ph) { auto o = falls(P, ph); for (int i = 0; i < NN; i++) if (o[i] > best[i]) { best[i] = o[i]; at[i] = ""; for (int x : P) at[i] += "OIL"[x]; at[i] += "/" + to_string(ph); } return o; };
    if (mode == "all") {
        long tot = 1; for (int i = 0; i < len; i++) tot *= 3;
        for (long s = 0; s < tot; s++) { V P(len); long q = s; for (auto& x : P) { x = q % 3; q /= 3; } for (int ph = 0; ph < 4; ph++) rep(P, ph); }
    } else if (mode == "repeat") {
        int reps = atoi(v[3]);
        for (int a = 0; a <= 2; a++) {
            long ta = pow(3, a) + .5, tb = pow(3, len) + .5;
            for (long s = 0; s < ta * tb; s++) {
                V A(a), B(len); long q = s; for (auto& x : A) { x = q % 3; q /= 3; } for (auto& x : B) { x = q % 3; q /= 3; }
                V P = A; for (int r = 0; r < reps; r++) P.insert(P.end(), B.begin(), B.end());
                for (int ph = 0; ph < 4; ph++) rep(P, ph);
            }
        }
    } else {
        double sec = atof(v[3]); mt19937_64 g(atoi(v[4])); int obj = atoi(v[5]);
        auto t0 = chrono::steady_clock::now(); auto on = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count() < sec; };
        while (on()) {
            V P(len); for (auto& x : P) x = g() % 3; int ph = g() % 4; long e = rep(P, ph)[obj];
            for (int stale = 0; stale < 300 && on(); stale++) { V Q = P; for (int j = 1 + g() % 3; j--;) Q[g() % len] = g() % 3; long f = rep(Q, ph)[obj]; if (f > e) stale = 0; if (f >= e) { e = f; P = Q; } }
        }
    }
    printf("%s, %d words. Largest fall of the floor after N rounds (negative: it has risen):", mode.c_str(), len);
    for (int i = 0; i < NN; i++) printf(" N=%d: %ld;", NS[i], best[i]); printf("  worst at 60: %s\n", at[4].c_str());
}
