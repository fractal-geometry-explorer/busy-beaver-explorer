// The numbers next to the big block at round ends, as a table that is tested for being closed.
// Round end: a visit to the left end (head in F) whose list ends in 1^k [N] with N the largest number, 2 mod 6, and new.
// Pattern: the R numbers before N, below 12 exactly, from 12 up by their remainder mod 6 (written r*).
// Every pattern found is put behind made-up regular lists (runs 1 mod 6, gaps 0 or 1 mod 6) at least TRIES times, with
// random numbers of the pattern and a random N, and followed for two round ends, whose patterns join the table.
// usage: endtable SECONDS SEED R TRIES [show]      g++ -O2 -o endtable endtable.cpp
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <random>
#include <set>
#include <vector>
typedef std::vector<int> List;
static const char *M = "1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE";
static std::mt19937_64 rng;
static int rnd(int n) { return rng() % n; }
static const int LEN = 120000, EXACT = 12;
static unsigned char t[LEN];

// the list from cell i to cell hi; false if two 0s stand side by side in it
static bool read_list(int i, int hi, List &out) {
    out.clear();
    int k = 0;
    while (hi > i && !t[hi]) hi--;
    while (i <= hi) {
        int r = 0;
        while (t[i + r]) r++;
        if (!r) return false;
        if (r == 1) k++;
        else out.push_back(k), out.push_back(r), k = 0;
        i += r + 1;
    }
    out.push_back(k);
    return true;
}
int main(int argc, char **v) {
    if (argc < 5) return 1;
    rng.seed(atoi(v[2]));
    int R = atoi(v[3]), tries = atoi(v[4]), w[12], d[12], to[12];
    for (int i = 0; i < 12; i++) {
        const char *q = M + i / 2 * 7 + i % 2 * 3;
        w[i] = q[0] - '0', d[i] = q[1] == 'R' ? 1 : -1, to[i] = q[2] == '-' ? -1 : q[2] - 'A';
    }
    std::map<List, int> id;
    std::vector<List> pattern;
    std::vector<int> starts;
    std::vector<std::set<int>> next;
    auto number = [&](const List &x) {
        auto r = id.emplace(x, (int)pattern.size());
        if (r.second) pattern.push_back(x), starts.push_back(0), next.emplace_back();
        return r.first->second;
    };
    number(List(R, 13));                                    // all numbers 1 mod 6
    long rounds = 0, halts = 0, silent = 0;
    size_t from = 0;
    for (time_t t0 = time(0); time(0) - t0 < atol(v[1]);) {
        int s = -1;
        for (size_t k = 0; k < pattern.size() && s < 0; k++)
            if (starts[(from + k) % pattern.size()] < tries) s = (from + k) % pattern.size();
        if (s < 0) s = rnd(pattern.size());
        from = s + 1, starts[s]++;
        List x{1 + 2 * rnd(6)}, y;
        for (int i = 2 + rnd(3); i > 0; i--) x.push_back(6 * (1 + rnd(3)) + 1), x.push_back(6 * (1 + rnd(3)) + rnd(2));
        if (R % 2) x.pop_back();
        for (int e : pattern[s]) x.push_back(e < EXACT ? e : e + 6 * rnd(2));
        int last = 6 * (35 + rnd(40)) + 2;
        x.push_back(last);
        memset(t, 0, LEN);
        int at = 20000, p = at - 1, lo = p, q = 0, ends = 0, now = s;
        for (size_t i = 0; i < x.size(); i++) {
            for (int j = 0; j < x[i]; j++) t[at] = 1, at += i % 2 ? 1 : 2;
            if (i % 2) at++;
        }
        int hi = at;
        for (long i = 0; i < 60000000 && ends < 2; i++) {
            int k = 2 * q + t[p];
            if (to[k] < 0) {
                if (halts++ < 8) {
                    printf("halts after %ld steps:", i);
                    for (int e : x) printf(" %d", e);
                    puts("");
                }
                break;
            }
            t[p] = w[k], p += d[k], q = to[k];
            if (p > hi && (hi = p) > LEN - 10) break;
            if (p >= lo) continue;
            lo = p;
            if (q != 5 || !read_list(p + 1, hi, y) || y.back() || (int)y.size() < R + 3) continue;
            int n = y[y.size() - 2];
            if (n % 6 != 2 || n == last || n <= 150 || n != *std::max_element(y.begin(), y.end())) continue;
            last = n;
            List z(y.end() - 2 - R, y.end() - 2);
            for (int &e : z) if (e >= EXACT) e = EXACT + e % 6;
            int g = number(z);
            next[now].insert(g), now = g, ends++, rounds++;
        }
        if (!ends && halts == 0) silent++;
    }
    printf("last %d numbers: %zu patterns, %ld round ends, %ld halts, %ld starts without a round end\n", R, pattern.size(), rounds,
           halts, silent);
    if (argc > 5)
        for (size_t i = 0; i < pattern.size(); i++) {
            for (int e : pattern[i]) printf(e < EXACT ? "%d " : "%d* ", e % (e < EXACT ? 99 : 6));
            printf(": %d starts, %zu next\n", starts[i], next[i].size());
        }
}
