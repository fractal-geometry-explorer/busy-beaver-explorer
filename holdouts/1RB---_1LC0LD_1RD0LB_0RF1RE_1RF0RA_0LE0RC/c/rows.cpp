// The two holdouts with the table 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC by the row rules (README.md, "One row decides").
//
//   g++ -O3 -march=native -o rows rows.cpp
//   ./rows 99408|79385 WAYSBACK [check]     check: print a digest of the whole stack instead of the report
//
// Row i has the value e[i] that the last way back read there and the marker left of it: a, b or c.  The markers b are kept as a list,
// because the head always turns at the last one.  All rows except the last change by at most 3 per way back; only the last one needs an
// addition of long numbers.  Of the lower rows only the top KEEP values stay in memory; the run stops with a message if the head ever
// needs a deeper one, so nothing is assumed about them.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef vector<u64> Big;

static size_t bits(const Big& a) {
    size_t n = a.size();
    while (n && !a[n - 1]) n--;
    return n ? 64 * n - __builtin_clzll(a[n - 1]) : 0;
}
static bool small(const Big& a, u64 lim) {
    return bits(a) <= 64 && (a.empty() || a[0] < lim);
}
static void add(Big& a, long d) {          // a += d, for small d; the result is not negative
    size_t i = 0;
    if (d >= 0) {
        u64 c = d;
        while (c) {
            if (i == a.size()) a.push_back(0);
            a[i] += c;
            c = a[i++] < c;
        }
    } else {
        u64 c = -d;
        while (c) {
            if (i == a.size()) { puts("negative row"); exit(3); }
            u64 old = a[i];
            a[i++] -= c;
            c = old < c;
        }
    }
}
// z = (mul * z + the rows in v + c) / 2, exactly
static void combine(Big& z, u64 mul, const vector<const Big*>& v, long c) {
    size_t n = z.size();
    for (auto p : v) n = max(n, p->size());
    z.resize(n + 1, 0);
    u128 carry = 0;
    size_t k = v.size();
    if (k == 0) {
        for (size_t i = 0; i <= n; i++) { carry += (u128)z[i] * mul; z[i] = (u64)carry; carry >>= 64; }
    } else {
        size_t m = n + 1;
        for (auto p : v) m = min(m, p->size());
        size_t i = 0;
        for (; i < m; i++) {
            carry += (u128)z[i] * mul;
            for (size_t j = 0; j < k; j++) carry += (*v[j])[i];
            z[i] = (u64)carry; carry >>= 64;
        }
        for (; i <= n; i++) {
            carry += (u128)z[i] * mul;
            for (size_t j = 0; j < k; j++) if (i < v[j]->size()) carry += (*v[j])[i];
            z[i] = (u64)carry; carry >>= 64;
        }
    }
    add(z, c);
    if (z[0] & 1) { puts("odd sum"); exit(3); }
    for (size_t i = 0; i + 1 < z.size(); i++) z[i] = z[i] >> 1 | z[i + 1] << 63;
    z.back() >>= 1;
    while (z.size() > 1 && !z.back()) z.pop_back();
}

int main(int argc, char** argv) {
    const size_t KEEP = 256;
    bool first = !strcmp(argv[1], "99408");
    long N = atol(argv[2]);
    bool check = argc > 3;
    vector<Big> e;                         // e[0] is the lowest row
    vector<char> m;                        // the marker left of it
    if (first) { e = {{23}, {8}, {7}, {24}, {26}}; m = {'-', 'b', 'c', 'b', 'c'}; }
    else { e = {{7}, {8}, {7}, {14}}; m = {'-', 'b', 'c', 'b'}; }
    vector<size_t> bs;
    for (size_t i = 0; i < m.size(); i++) if (m[i] == 'b') bs.push_back(i);
    size_t dropped = 0;                    // rows below this one have no value in memory
    long odd = 0, bestodd = 0, evens = 0, nextrep = 1000;
    size_t deep = 0;
    double worst = 0;
    long lastsmall[7] = {0};               // last way back with a last row below 2^4, 2^8, 2^16, ...
    u64 minrow = ~0ull; long minrowat = 0;
    vector<const Big*> v;
    for (long t = 1; t <= N; t++) {
        size_t n = e.size() - 1;
        if (bs.empty()) { printf("no marker b left at way back %ld\n", t); return 1; }
        size_t j = bs.back();              // the head turns at the marker left of row j
        if (j < dropped) { printf("way back %ld needs row %zu, dropped below %zu\n", t, j, dropped); return 2; }
        bs.pop_back();
        // the way left, row by row; c collects the small terms of twice the new last row
        v.clear();
        long c;
        bool grow = !(e[n][0] & 1);
        Big nw;
        if (!grow) c = 7 + (m[n] == 'a' ? 4 : 0);              // f = (3e + 7) / 2, or (3e + 11) / 2 at a marker a
        else {
            if (small(e[n], 6)) { printf("last row %llu at way back %ld: the rules have no answer\n", (unsigned long long)e[n][0], t); return 1; }
            c = m[n] == 'a' ? 2 : 0;                         // 1 + (e/2 - 1), and 1 more at a marker a
            v.push_back(&e[n]);
        }
        for (size_t i = n; i-- > j;) {                         // e/2 or (e - 5)/2, and 1 more at a marker a
            v.push_back(&e[i]);
            c += (e[i][0] & 1 ? -5 : 0) + (m[i] == 'a' ? 2 : 0);
        }
        // the parities on the way back
        size_t top = grow ? n + 1 : n;
        static vector<int> d; d.assign(n + 1 - j, 0);
        int prev = 1;
        vector<char> nm(top + 1 - j);
        for (size_t i = j; i <= top; i++) {
            bool f = i == j;
            nm[i - j] = f ? 'a' : prev ? 'b' : 'c';
            int take = f || prev ? 2 : 1;
            if (i == top) { c -= 2 * take; break; }
            bool isodd = e[i][0] & 1;
            d[i - j] = 1 + isodd + (m[i] == 'a') - take;
            prev = (e[i][0] + d[i - j]) & 1;
        }
        if (grow) { nw.clear(); combine(nw, 0, v, c); }
        else combine(e[n], 3, v, c);
        for (size_t i = j; i < top; i++) {
            if (d[i - j]) add(e[i], d[i - j]);
            if (small(e[i], minrow)) { minrow = e[i][0]; minrowat = t; }
        }
        if (grow) { e.push_back(nw); m.push_back('c'); evens++; }
        for (size_t i = j; i <= top; i++) { m[i] = nm[i - j]; if (m[i] == 'b') bs.push_back(i); }
        while (e.size() - dropped > KEEP) Big().swap(e[dropped++]);
        // how close it came
        const Big& z = e.back();
        deep = max(deep, top - j + 1);
        if (z[0] & 1) odd++;
        else {
            if (!check && odd > bestodd) {
                bestodd = odd;
                if (odd >= 8 && !bs.empty()) printf("  way back %ld: a series of %ld odd last rows has ended, lowest b %zu rows from the end\n", t, odd, top - bs[0]);
            }
            odd = 0;
        }
        size_t b = bits(z);
        for (int k = 0; k < 7; k++) if (b <= (size_t)4 << k) lastsmall[k] = t;
        if (!check && !(z[0] & 1) && t > 100) {                // z + 4 = 2^i * u, and u = 1 or 3 leads to a last row of 4 or 2
            size_t i = 0, w = 0;
            Big y = z; add(y, 4);
            while (!y[w]) w++;
            i = 64 * w + __builtin_ctzll(y[w]);
            double r = double(i) / bits(y);
            if (r > worst) { worst = r; printf("  way back %ld: last row + 4 is divisible by 2^%zu and has %zu bits\n", t, i, bits(y)); }
        }
        if (!check && (t == nextrep || t == N)) {
            printf("ways back %ld: %zu rows, last row %zu bits (10^%.0f steps or more), new rows %ld, lowest marker b left of row %zu, %zu markers b, "
                   "longest way left %zu rows, smallest inner row so far %llu (way back %ld)\n",
                   t, e.size(), b, floor((b - 1) * 0.30102), evens, bs.empty() ? 0 : bs[0], bs.size(), deep, (unsigned long long)minrow, minrowat);
            fflush(stdout);
            nextrep = min(nextrep * 10, max(nextrep + 1000000, nextrep));
            if (nextrep > 1000000) nextrep = t + 1000000;
        }
    }
    if (check) {
        const u64 P = 2305843009213693951ull;
        u64 h = 0;
        for (size_t i = dropped; i < e.size(); i++) {
            u128 r = 0;
            for (size_t k = e[i].size(); k--;) r = ((r << 64) % P + e[i][k]) % P;
            h = ((u128)h * 1000003 + (u64)r + m[i]) % P;
        }
        printf("%zu %zu %zu %llu\n", e.size(), dropped, bits(e.back()), (unsigned long long)h);
        return 0;
    }
    printf("last way back with a last row of at most 4, 8, 16, 32, 64, 128, 256 bits:");
    for (long x : lastsmall) printf(" %ld", x);
    puts("");
}
