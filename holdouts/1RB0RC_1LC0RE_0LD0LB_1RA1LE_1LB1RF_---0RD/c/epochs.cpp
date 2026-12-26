// Fast version of `epoch` (lean/Reset.lean, py/epochmap.py): the map from the right word at the start of an epoch to the next.
//
// The word on the right is a stack with its first letter on top, and sigma^n rewrites it in place.  The number of applications n is
// kept as the binary digits of n - 1: going one digit deeper takes 1 or 2 of them away and puts d - 2 ones back, so no big numbers
// are needed.  Whatever sigma rewrites lies above the deepest cell it reads, so a failure needs no undo: the map is then undefined.
//
// usage: g++ -O2 -o epochs epochs.cpp;  ./epochs N          N epochs from blank tape, one line each
//                                       ./epochs N print    the words themselves (to compare with epochmap.py)
//                                       ./epochs N save F   the word at the start of epoch N + 1 into file F
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
typedef vector<char> W;      // letters as 0 and 1, the first letter of the word at the back

static uint64_t work, deepest;

// sigma on the word w, in place; false if it meets the end of the word
struct Level { size_t top; int d, m4; };
static vector<char> cnt;     // the digits of n - 1, lowest at the back
static vector<Level> lev;

static bool dec(int by) {    // n - 1 -= by; false if negative
    while (by--) {
        size_t i = cnt.size();
        while (i > 0 && !cnt[i - 1]) i--;
        if (!i) return false;
        cnt[i - 1] = 0;
        for (size_t k = i; k < cnt.size(); k++) cnt[k] = 1;
        work += cnt.size() - i;
    }
    return true;
}

static bool sigma(W& w) {
    size_t top = w.size();   // the current word is w[0 .. top)
    cnt.clear(); lev.clear();
    bool more = true;
    while (true) {
        // rewriting steps that stay on the first three letters
        while (more) {
            work++;
            if (top >= 2 && !w[top - 1] && w[top - 2]) { w[top - 2] = 0; more = dec(1); }
            else if (top >= 3 && !w[top - 1] && !w[top - 2] && !w[top - 3]) { w[top - 2] = w[top - 3] = 1; more = dec(1); }
            else break;
        }
        if (!more) break;
        if (top < 3) return false;
        size_t i = top - 2;
        while (i > 0 && w[i - 1]) i--;
        int d = top - 2 - i;
        if (d == 0 || i == 0) return false;
        work += d;
        // n - 1 = 4 q + s: the period is 4 for d = 1 and 2 otherwise
        auto pop = [&] { if (cnt.empty()) return 0; int b = cnt.back(); cnt.pop_back(); return b; };
        int s = pop();
        if (d == 1) s += 2 * pop();
        lev.push_back({top, d, s + 1});
        for (int k = 0; k < d - 2; k++) cnt.push_back(1);
        top = i;
    }
    deepest = max<uint64_t>(deepest, w.size() - top);
    for (const Level& l : lev) {
        size_t t = l.top;
        if (l.d == 1) {
            static const char* f[4] = {"001", "010", "000", "011"};
            for (int k = 0; k < 3; k++) w[t - 1 - k] = f[l.m4 % 4][k] - '0';
        } else {
            w[t - 1] = 0; w[t - 2] = l.m4 % 2;
            for (int k = 0; k < l.d; k++) w[t - 3 - k] = 1;
        }
    }
    return true;
}

// The left word at the end of the epoch, near end at the back; letters 0, 1, 2 (= X).
static bool finish(const W& r, W& left, uint64_t& bits) {
    size_t top = r.size(), ones = 0;
    while (top > 0 && r[top - 1]) { top--; ones++; }
    // digits (k, form), near the head first
    vector<pair<uint32_t, char>> ds;
    ds.reserve(top / 3);
    for (size_t i = top; i > 0;) {
        if (i < 3 || r[i - 1]) return false;
        int form = r[i - 2]; size_t skip = 2;
        if (!r[i - 3]) form += 2, skip = 3;
        size_t j = i - skip;
        while (j > 0 && r[j - 1]) j--;
        ds.push_back({uint32_t(i - skip - j - (form < 2)), char(form)});
        i = j;
    }
    if (ds.empty() || ds.back().first) return false;
    // t - 1 as binary digits, lowest at the back; the digits written, last letter first
    vector<char> t;
    W out;
    auto low = [&](int form) { t.push_back(form >> 1); t.push_back(form & 1); };
    low(ds.back().second);
    for (size_t a = ds.size() - 1; a-- > 0;) {
        uint32_t k = ds[a].first; int form = ds[a].second;
        if (k == 0) { out.push_back(2); out.push_back(1); low(form); }
        else {
            out.push_back(2); out.push_back(0);
            for (uint32_t e = 1; e < k; e++) { char b = 0; if (!t.empty()) b = t.back(), t.pop_back(); out.push_back(b); }
            out.push_back(1);
            // 2 q + form, form up to 3
            if (form > 1) { size_t i = t.size(); while (i > 0 && t[i - 1]) t[--i] = 0; if (i) t[i - 1] = 1; else t.insert(t.begin(), 1); }
            t.push_back(form & 1);
        }
    }
    // the register: 2^ones + (t - 1), then 0 X, then the digits written (near the head first)
    size_t z = 0;
    while (z < t.size() && !t[z]) z++;
    t.erase(t.begin(), t.begin() + z);
    if (t.size() <= ones) {
        t.insert(t.begin(), ones - t.size(), 0);
        t.insert(t.begin(), 1);
    } else {                                   // the block of ones is shorter than t - 1: add 2^ones to it
        size_t i = t.size() - ones;
        while (i > 0 && t[i - 1]) t[--i] = 0;
        if (i) t[i - 1] = 1; else t.insert(t.begin(), 1);
    }
    left = t;
    left.push_back(0); left.push_back(2);
    left.insert(left.end(), out.rbegin(), out.rend());
    bits = t.size();
    return true;
}

static bool reset(const W& left, W& w) {
    w.assign(4, 0);
    bool B = true;
    for (size_t i = left.size(); i-- > 0;) {
        char e = left[i];
        if (B) {
            if (e == 2) { w.back() = 1; w.push_back(0); w.push_back(1); }
            else if (e == 0) { w.push_back(0); B = false; }
            else if (!w.back()) { w.back() = 1; w.push_back(0); }
            else { size_t n = w.size(); if (n < 3) return false; w[n - 1] = w[n - 2] = w[n - 3] = 0; w.push_back(0); }
        } else if (e == 1) { if (!sigma(w)) return false; w.push_back(0); B = true; }
        else { w.push_back(0); if (!sigma(w)) return false; }
    }
    w.pop_back();
    return true;
}

static size_t ordered(const W& r) {            // the end made of blocks 0^(3j) 1 and the final 000
    size_t n = r.size(), i = 3, z = 0, good = 3;
    if (n < 3 || r[0] || r[1] || r[2]) return 0;
    // from the last letter backwards: 000, then 1 0^(3j) again and again
    while (i < n && r[i]) {
        i++; z = 0;
        while (i < n && !r[i]) i++, z++;
        if (z < 3) break;
        good = i - z % 3;
        if (z % 3) break;
    }
    return good;
}

int main(int c, char** v) {
    if (c < 2) { fprintf(stderr, "usage: epochs N [print | save FILE]\n"); return 1; }
    int n = atoi(v[1]);
    bool print = c > 2 && !strcmp(v[2], "print");
    W r = {0, 0, 0}, left, s;
    for (int i = 1; i <= n; i++) {
        auto t0 = chrono::steady_clock::now();
        size_t o = ordered(r), len = r.size();
        uint64_t bits = 0;
        work = deepest = 0;
        if (!finish(r, left, bits)) { printf("epoch %d: undefined at the end of the epoch\n", i); return 0; }
        if (!reset(left, s)) { printf("epoch %d: undefined in the reset\n", i); return 0; }
        size_t same = 0, k = min(r.size(), s.size());
        while (same < k && r[same] == s[same]) same++;
        size_t front = 0;
        while (front < k && r[r.size() - 1 - front] == s[s.size() - 1 - front]) front++;
        if (print) { string x(s.rbegin(), s.rend()); for (char& ch : x) ch += '0'; puts(x.c_str()); }
        else {
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            printf("epoch %d: word %zu, ordered end %zu, carries 2^%llu, end kept %zu, start kept %zu, deepest %llu of %zu, work %llu, %.1f s\n", i, len, o,
                   (unsigned long long)bits - 1, same, front, (unsigned long long)deepest, s.size(), (unsigned long long)work, sec);
            fflush(stdout);
        }
        swap(r, s);
    }
    if (!print) {
        printf("share of 1s in each tenth of the word before epoch %d:", n + 1);
        for (int k = 0; k < 10; k++) {
            size_t a = r.size() * k / 10, b = r.size() * (k + 1) / 10, ones = 0;
            for (size_t i = a; i < b; i++) ones += r[r.size() - 1 - i];
            printf(" %.3f", double(ones) / double(max<size_t>(b - a, 1)));
        }
        size_t best = 0, run = 0;
        for (char ch : r) best = max(best, run = ch ? run + 1 : 0);
        printf("; longest block of 1s %zu\n", best);
    }
    if (c > 3 && !strcmp(v[2], "save")) {
        FILE* f = fopen(v[3], "wb");
        string x(r.rbegin(), r.rend()); for (char& ch : x) ch += '0';
        fwrite(x.data(), 1, x.size(), f); fclose(f);
    }
}
