// How fast the gates of 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- shrink or grow, from the recurrence of
// lean/Doubling.lean (structure Next) alone.  decode/NOTES.md, "Which gates shrink".
//   g++ -O2 -o drifts c/drifts.cpp
//   ./drifts random K R SEED     K gates behind a constant one, R random starts: the two kinds of pattern, and speeds
//   ./drifts real FILE K         the real front (py/front_values.txt): change of each gate over its period 3*2^k
// Lengths and visits are kept mod 2^64; the recurrence halves once per gate, so K up to about 40 is safe.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <map>
#include <random>
#include <string>
#include <vector>
typedef uint64_t U;
struct G { std::vector<int> a; std::vector<U> n, t; };
static U half(U t, U n1, int a1, int a) { U x = t + n1 + a1 - 3 * a - 1; if (x & 1) { puts("odd sum"); exit(1); } return (U)((int64_t)x >> 1); }

static void random_starts(int K, int R, int seed) {
    std::mt19937_64 r(seed);
    std::map<std::string, long> C;
    std::vector<long> cnt(K), neg(K), zero(K); std::vector<double> sq(K);
    for (int q = 0; q < R; q++) {
        long L = (3l << K) + K + 2;
        G g; int a0 = r() & 1; U n0 = r() >> 8, t0 = r() >> 8;
        if (!((n0 + t0) & 1)) t0++;                                    // the constant gate obeys its own parity rule
        g.a.assign(L, a0); g.n.assign(L, n0); g.t.assign(L, t0);
        bool any = false, moved = false; int kind = -1; long sprev = 0, pprev = 1;
        for (int j = 1; j < K; j++) {
            L--; G h; h.a.resize(L); h.n.resize(L); h.t.resize(L);
            h.a[0] = r() & 1; h.n[0] = r() >> 8;
            for (long i = 0; i < L; i++) {
                h.t[i] = half(g.t[i], g.n[i + 1], g.a[i + 1], g.a[i]);
                if (i + 1 < L) { h.n[i + 1] = h.n[i] + h.a[i] - g.a[i + 1]; h.a[i + 1] = (h.n[i + 1] + 1 + h.a[i] + h.t[i]) & 1; }
            }
            long p = 0, H = 3l << (K - 1);
            for (int e = -1; !p; e++) { long c = e < 0 ? 1 : 3l << e, i = 0; while (i < H && h.a[i] == h.a[i + c]) i++; if (i == H) p = c; }
            long ch = (int64_t)(h.n[p] - h.n[0]), s = (int64_t)(h.t[p] - h.t[0]);
            any |= ch < 0; moved |= p > 1;
            if (p >= 12) {
                int k = -1, classes = 0;                                 // crossings that do not change over p/2; k: over p/4
                for (int c = 0; c < 3; c++) {
                    bool same = true; for (long i = c; i < p; i += 3) same &= h.a[i] == h.a[i + p / 2];
                    if (!same) continue;
                    classes++; k = h.a[c] ^ h.a[c + p / 4];
                    for (long i = c; i < p; i += 3) if ((h.a[i] ^ h.a[i + p / 4]) != k) k = 9;
                }
                std::string ks = classes == 1 && k < 2 ? (k ? "still" : "drifting") : "NEITHER";
                if (kind < 0) C["the first gate of period 12 is " + ks + ", visits of the gate in front change by an " + (sprev & 1 ? "odd" : "even") + " number"]++;
                else C[std::string("behind a ") + (kind ? "still" : "drifting") + " gate a " + ks + " one, period " + (p == 2 * pprev ? "doubled" : "NOT doubled") + (kind ? (ch ? ", speed NOT 0" : ", speed 0") : "")]++;
                kind = k;
                if (!k) { cnt[j]++; neg[j] += ch < 0; zero[j] += !ch; double d = (double)ch / p; sq[j] += d * d * p; }
            }
            sprev = s; pprev = p; g = h;
        }
        C[!moved ? "starts where no gate moves" : any ? "starts with a shrinking gate" : "starts WITHOUT a shrinking gate"]++;
    }
    for (auto &x : C) printf("%8ld  %s\n", x.second, x.first.c_str());
    puts("drifting kind only:");
    for (int j = 5; j < K; j++) if (cnt[j]) printf("gate %d: %ld starts, shrinks %.2f, speed 0 %.2f, rms speed * sqrt(period) %.2f\n", j, cnt[j], (double)neg[j] / cnt[j], (double)zero[j] / cnt[j], sqrt(sq[j] / cnt[j]));
}

static void real_front(const char *file, int K) {
    FILE *f = fopen(file, "r"); char s[400], w[400]; std::vector<U> n, t, n0; std::vector<int> a; std::vector<double> len; int x;
    auto mod = [](const char *p) { U v = 0; for (; *p; p++) v = v * 10 + (*p - '0'); return v; };
    while ((int)n.size() < K && fgets(s, 400, f)) { char q[400]; if (s[0] == '#' || sscanf(s, "%399s %d %399s", w, &x, q) != 3) continue; n.push_back(mod(w)); len.push_back(atof(w)); a.push_back(x); t.push_back(mod(q)); }
    K = n.size(); n0 = n; std::vector<std::vector<long>> at(K);
    long next = 3, Q = 3l << (K > 4 ? K - 4 : 0);
    for (long i = 0; i < Q;) {                                       // gate 2, the first line, is constant
        int pa = a[0], pa1 = a[0]; U pt = t[0], pn1 = n[0];
        for (int j = 1; j < K; j++) {
            U u = half(pt, pn1, pa1, pa), m1 = n[j] + a[j] - pa1; int b1 = (m1 + 1 + a[j] + u) & 1;
            pa = a[j]; pa1 = b1; pt = u; pn1 = m1; n[j] = m1; a[j] = b1;
        }
        if (++i == next) { for (int j = 0; j < K; j++) at[j].push_back((int64_t)(n[j] - n0[j])); next *= 2; }
    }
    for (int j = 0; j < K; j++) {
        double d = (double)at[j].back() / Q;
        printf("gate %d, %.3g words: change over 3, 6, 12, ... cycles", j + 2, len[j]);
        for (long c : at[j]) printf(" %ld", c);
        printf("; speed %.4g", d); if (d < 0) printf(", runs out after about %.4g cycles", len[j] / -d); puts("");
    }
}

int main(int c, char **v) {
    if (c == 5 && std::string(v[1]) == "random") random_starts(atoi(v[2]), atoi(v[3]), atoi(v[4]));
    else if (c == 4 && std::string(v[1]) == "real") real_front(v[2], atoi(v[3]));
    else return puts("see the top of c/drifts.cpp"), 1;
}
