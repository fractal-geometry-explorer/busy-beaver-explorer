// The set of turnset.cpp, extended to tapes with short digits. Table 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---.
//
// All tapes are taken when E reads a 0 and the cell right of it is 1: left cells L, the 0, right cells R.
//  R = 1 and a list of digits, a sea (01)^w before each: 0001 (0), 0011 (1), 0010 (2), and the short digits 000 (m) and 001 (n).
//    The last digit (the top) is 2. A word can have several readings; those with the fewest short digits count, and a tape is in
//    the set if one of them passes.
//  L and the digits before the first short digit follow the rules of turnset.cpp (shape, parity, inequality).
//  Behind a short digit at place j, look at each digit d = 1, 2 below the top, at distance k = 0, 1, ... from the short digit.
//    G = sum of w_i 3^(i-j) over the places i before d, from the place after the previous short digit (from place 0 if there is
//    none). Needed: G >= need, with need = 3d for k = 0; 3^(k+1) for k > 0 and d = 1; 3^(k+1) + 4 for k > 0 and d = 2;
//    1 less behind n; and at the first short digit 1 less if L ends in 111, 2 more if L is empty and j = 0.
//  Parity at the first short digit if its sea is 0 or 1, no 2 stands before it and the digit after it is 0, 1 or short: pairs 10
//    plus walls in L (011 counts as a wall) plus the number of digits 1 before it is odd for m and even for n; the other way round
//    if L ends in 111. No condition if L is empty.
//  Behind n, or m with an empty sea, digits 2 with empty seas are not followed by a digit 1 with an empty sea.
//
//   shiftset SEED TAPES SEAMAX MOREDIGITS   draws random tapes, runs each until it is in the set again, reports halts
//   shiftset check < FILE                   lines L|R: how many of the tapes with R = 1... are in the set
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <vector>
typedef long long ll;
typedef long double ld;
static const char *TABLE[6] = {"1RB1RF", "1RC0RA", "1LD1RE", "1LE0LE", "0RA0LD", "0RB---"};
struct Digit { ll w; char d; };                              // d is 0, 1, 2, m or n
static bool is_short(char d) { return d == 'm' || d == 'n'; }

// The largest V allowed behind L, or -1 if L does not have the shape or the parity.
static ld capacity(const std::string &L) {
    if (L.empty()) return 0;
    if (L == "1") return 1;
    std::vector<ll> sea; std::vector<std::string> brk;       // sea[i] stands before brk[i]
    for (size_t i = 0; i < L.size();) {
        ll k = 0; std::string b;
        while (!L.compare(i, 2, "10")) { k++; i += 2; }
        while (i < L.size() && L.compare(i, 2, "10")) b += L[i++];
        if (b == "0111" && i == L.size()) { sea.push_back(k); brk.push_back("0"); k = 0; b = "111"; }
        sea.push_back(k); brk.push_back(b);
    }
    int n = brk.size(), parity = 0;
    const std::string &last = brk[n - 1];
    if (last != "1" && last != "11" && last != "111") return -1;
    for (int i = 0; i < n; i++) {
        const std::string &b = brk[i], before = i ? brk[i - 1] : "11";
        bool end = i == n - 1, mark = !end && b != "11";
        if (mark && b != "0" && b != "1" && b != "011") return -1;
        if (mark && before != "11") return -1;
        if (end && b == "1" && before == "0") return -1;
        if (end && b == "11" && before != "11") return -1;
        if (sea[i] < 1 && !(end && b == "111" && before == "0")) return -1;
        if (sea[i] < 2 && (mark || (end && b == "11") || (!i && !(end && b == "1")))) return -1;
        parity ^= sea[i] & 1;
        if ((mark || (end && b == "11")) && parity) return -1;
        if (b == "11" || b == "011") parity ^= 1;
    }
    if (last == "11") return 0;
    ld D = 0, weight = last == "111" ? 1.0L / 3 : 1;
    for (int i = n - 1; i >= 0; i--) {
        if (i < n - 1) {
            if (brk[i] == "0") D += weight;
            if (brk[i] != "11") break;
            weight /= 3;
        }
        D += weight * sea[i];
    }
    return last == "1" ? D + 1 : D;
}


static bool passes(const std::string &L, ld cap, const std::vector<Digit> &o) {
    int n = o.size(), first = -1;
    if (!n || o[n - 1].d != '2') return false;
    bool e111 = L.size() > 2 && !L.compare(L.size() - 3, 3, "111");
    ld V = 0, G = 0, q = 1;                                  // q = 3^i before the first short digit, 3^(i-j) seen from the last one j
    for (int i = 0, last = -1, ones = 0, twos = 0; i < n - 1; i++, q *= 3) {
        char d = o[i].d;
        if (is_short(d)) {
            if (first >= 0) { G = 0; q = 1; for (int k = i; k > last; k--) { G += o[k].w * q; q /= 3; } }
            else { G += o[i].w * q; G /= q; }
            if (first < 0) {
                first = i;
                if (!L.empty() && i < n - 2 && !twos && o[i].w <= 1 && o[i + 1].d != '2') {
                    int p = ones, end = e111 ? 3 : L.size() > 1 && L[L.size() - 2] == '1' ? 2 : 1;
                    for (size_t k = 0; k + end < L.size();) {
                        if (!L.compare(k, 2, "10") || !L.compare(k, 2, "11")) { p++; k += 2; }
                        else if (!L.compare(k, 3, "011")) { p++; k += 3; }
                        else k++;
                    }
                    if (p % 2 != ((d == 'm') != e111)) return false;
                }
            }
            if (d == 'n' || o[i].w == 0) {
                int k = i + 1;
                while (k < n - 1 && o[k].d == '2' && !o[k].w) k++;
                if (k > i + 1 && o[k].d == '1' && !o[k].w) return false;
            }
            last = i; q = 1;
            continue;
        }
        if (d == '1') ones++;
        if (d == '2') twos++;
        if (first < 0) { V += (d - '0') * q; if (d != '0' && V > cap + 1e-12L) return false; }
        else if (d != '0') {
            ld need = i == last + 1 ? 3 * (d - '0') : q + (d == '2' ? 4 : 0);
            if (o[last].d == 'n') need -= 1;
            if (last == first) need += L.empty() && !first ? 2 : e111 ? -1 : 0;
            if (G < need - 1e-9L) return false;
        }
        G += o[i].w * q;
    }
    return true;
}

// Tries every reading of R with the fewest short digits (at most 200 of them).
static bool in_set(const std::string &L, const std::string &R) {
    if (R.empty() || R[0] != '1') return false;
    ld cap = capacity(L);
    if (cap < 0) return false;
    int n = R.size();
    std::string s = R + "0000";
    std::vector<int> best(n + 5, 1 << 20);
    for (int i = n; i < n + 5; i++) best[i] = i <= n + 1 ? 0 : 1 << 20;     // the last 0 of the top 0010 may be blank
    auto word = [&](int i, char &d) { const char *x = &s[i]; d = 0;
        if (x[0] == '0' && x[1] == '0') d = x[2] == '0' ? (x[3] == '1' ? '0' : 0) : x[3] == '1' ? '1' : '2'; };
    for (int i = n - 1; i > 0; i--) {
        char d; word(i, d);
        if (s[i] == '0' && s[i + 1] == '1') best[i] = best[i + 2];
        if (d) best[i] = best[i + 4];
        if (s[i] == '0' && s[i + 1] == '0' && i + 3 < n) best[i] = std::min(best[i], best[i + 3] + 1);
    }
    if (n < 2 || best[1] >= 1 << 20) return false;
    int tries = 0;
    std::vector<Digit> o;
    std::function<bool(int, ll)> go = [&](int i, ll w) -> bool {
        if (tries > 200) return false;
        if (i >= n) { tries++; return !w && passes(L, cap, o); }
        while (s[i] == '0' && s[i + 1] == '1') { i += 2; w++; }
        if (i >= n) { tries++; return false; }
        char d; word(i, d);
        if (d && best[i + 4] == best[i]) { o.push_back({w, d}); if (go(i + 4, 0)) return true; o.pop_back(); }
        if (i + 3 < n && s[i] == '0' && s[i + 1] == '0' && best[i + 3] + 1 == best[i]) {
            o.push_back({w, s[i + 2] == '0' ? 'm' : 'n'}); if (go(i + 3, 0)) return true; o.pop_back();
        }
        return false;
    };
    return go(1, 0);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "check")) {
        ll n = 0, in = 0;
        for (std::string s; getline(std::cin, s);) {
            size_t p = s.find('|');
            if (s.compare(p + 1, 1, "1")) continue;
            n++;
            if (in_set(s.substr(0, p), s.substr(p + 1))) in++; else if (getenv("SHOW")) puts(s.c_str());
        }
        printf("%lld tapes with R = 1..., %lld in the set, %lld not\n", n, in, n - in);
        return 0;
    }
    if (argc < 5) { fprintf(stderr, "shiftset SEED TAPES SEAMAX MOREDIGITS | shiftset check\n"); return 1; }
    std::mt19937_64 g(atoi(argv[1]));
    ll tapes = atoll(argv[2]), made = 0, shorts = 0, once = 0, later = 0, halts = 0, cut = 0; int seamax = atoi(argv[3]), more = atoi(argv[4]), most = 0;
    auto U = [&](int n) { return (int)(g() % n); };
    static const char *inner[] = {"11", "11", "11", "0", "0", "1", "011"}, *end[] = {"1", "1", "1", "111", "11"},
                      *digit[] = {"0001", "0011", "0010", "0001", "0011", "0010", "000", "001"};
    while (made < tapes) {
        std::string L, R = "1";
        int kind = U(20);
        if (kind == 1) L = "1";
        if (kind > 1) for (int j = U(4); j >= 0; j--) {
            int most_sea[] = {1, 2, 4, 10, seamax};
            for (int k = U(8) ? 1 + U(most_sea[U(5)]) : 0; k > 0; k--) L += "10";
            L += j ? inner[U(7)] : end[U(5)];
        }
        if (capacity(L) < 0) continue;
        bool has = false;
        for (int j = more + U(8 - more); j >= 0; j--) {
            int width[] = {0, 0, 1, 2, 3, U(seamax)}, d = j ? U(8) : 2;
            for (int w = width[U(6)]; w > 0; w--) R += "01";
            R += digit[d]; has |= d > 5;
        }
        R.pop_back();                                        // the last 0 of the top is blank
        if (!in_set(L, R)) continue;
        made++; shorts += has;
        std::string l = L, r(R.rbegin(), R.rend());          // both with the cell next to the head last
        char a = '0'; int s = 4, turns = 0;
        for (ll t = 0;; t++) {
            if (t && s == 4 && a == '0') {
                std::string right(r.rbegin(), r.rend());
                while (!right.empty() && right.back() == '0') right.pop_back();
                if (!right.empty() && right[0] == '1') {
                    turns++;
                    size_t p = l.find('1');
                    if (in_set(p == std::string::npos ? "" : l.substr(p), right)) { (turns > 1 ? later : once)++; break; }
                }
            }
            if (t >= 3000000) { cut++; break; }
            const char *x = TABLE[s] + (a == '0' ? 0 : 3);
            if (x[0] == '-') { halts++; printf("halt: %s|%s\n", L.c_str(), R.c_str()); break; }
            s = x[2] - 'A';
            std::string &to = x[1] == 'R' ? l : r, &from = x[1] == 'R' ? r : l;
            to.push_back(x[0]);
            if (from.empty()) a = '0'; else { a = from.back(); from.pop_back(); }
        }
        if (turns > most) most = turns;
    }
    printf("%lld tapes (%lld with a short digit): %lld in the set at the next turn with R = 1..., %lld later (at most %d such turns), %lld halt, %lld cut off\n",
           made, shorts, once, later, most, halts, cut);
}
