// How exactly must the numbers be known?  Runs this table from blank tape and, every 200 to 4200 steps, redraws all long
// numbers on the tape: stretches 1^n, (10)^n, (100)^n (any phase) with n at or above a limit get a new n with the same
// remainder (mod Q, Q and Q/3), drawn from the SPAN smallest at or above the limit.  A finite proof that keeps numbers
// below the limits exactly and only remainders above them would need every such run to go on for ever.
// usage: redraw SEED LIMIT1 LIMIT10 LIMIT100 Q SPAN SECONDS      g++ -O2 -o redraw redraw.cpp
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <random>
#include <vector>
typedef std::vector<unsigned char> Cells;
static const char *M = "1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE";
static std::mt19937_64 rng;
static long rnd(long n) { return rng() % n; }
static long limit[4], mod[4], span;

// the longest stretch u^n from cell i on, |u| <= 3 (n >= 2 if |u| > 1); period 0 if there is none
static int stretch(const Cells &s, size_t i, long &n) {
    size_t best = 0;
    int period = 0;
    for (int p = 1; p <= 3 && i + p <= s.size(); p++) {
        bool same = true;
        for (int j = 1; j < p; j++) same = same && s[i + j] == s[i];
        if (p == 1 ? !s[i] : same) continue;
        size_t e = i + p;
        while (e < s.size() && s[e] == s[e - p]) e++;
        long k = (e - i) / p;
        if ((k >= 2 || p == 1) && k * p > (long)best) best = k * p, period = p, n = k;
    }
    return period;
}
static Cells redraw(const Cells &s) {
    Cells out;
    for (size_t i = 0; i < s.size();) {
        long n = 0;
        int p = stretch(s, i, n);
        if (!p) { out.push_back(s[i++]); continue; }
        long m = n < limit[p] ? n : limit[p] + (n - limit[p]) % mod[p] + mod[p] * rnd(span);
        for (long j = 0; j < m * p; j++) out.push_back(s[i + j % p]);
        i += n * p;
    }
    return out;
}
int main(int argc, char **v) {
    if (argc < 8) return 1;
    rng.seed(atoi(v[1]));
    for (int p = 1; p <= 3; p++) limit[p] = atol(v[1 + p]);
    mod[1] = mod[2] = atol(v[5]), mod[3] = mod[1] / 3, span = atol(v[6]);
    int w[12], d[12], to[12];
    for (int i = 0; i < 12; i++) {
        const char *q = M + i / 2 * 7 + i % 2 * 3;
        w[i] = q[0] - '0', d[i] = q[1] == 'R' ? 1 : -1, to[i] = q[2] == '-' ? -1 : q[2] - 'A';
    }
    const long N = 200000;
    Cells t(N);
    long halts = 0, runs = 0, draws = 0, grown = 0;
    double steps = 0;
    for (time_t t0 = time(0); time(0) - t0 < atol(v[7]); runs++) {
        std::fill(t.begin(), t.end(), 0);
        long p = N / 2, lo = p, hi = p;
        int q = 0;
        for (int r = 0; r < 3000; r++) {
            long g = r ? 200 + rnd(4000) : 3000 + rnd(60000), i = 0;
            for (; i < g; i++) {
                int k = 2 * q + t[p];
                if (to[k] < 0) break;
                t[p] = w[k], p += d[k], q = to[k];
                lo = std::min(lo, p), hi = std::max(hi, p);
            }
            steps += i;
            if (i < g) { halts++; break; }
            if (hi - lo > 6000) { grown++; break; }
            Cells l(t.begin() + lo, t.begin() + p), a(t.begin() + p + 1, t.begin() + hi + 1);
            std::reverse(l.begin(), l.end());               // both sides read from the head outwards
            while (!l.empty() && !l.back()) l.pop_back();
            while (!a.empty() && !a.back()) a.pop_back();
            l = redraw(l), a = redraw(a), draws++;
            int h = t[p];
            std::fill(t.begin() + lo, t.begin() + hi + 1, 0);
            p = N / 2, t[p] = h, lo = p - (long)l.size(), hi = p + (long)a.size();
            for (size_t i = 0; i < l.size(); i++) t[p - 1 - i] = l[i];
            std::copy(a.begin(), a.end(), t.begin() + p + 1);
        }
    }
    printf("limits %ld %ld %ld, mod %ld: %ld of %ld runs halt, %ld redraws, %.3g steps, %ld runs stopped for length\n",
           limit[1], limit[2], limit[3], mod[1], halts, runs, draws, steps, grown);
}
