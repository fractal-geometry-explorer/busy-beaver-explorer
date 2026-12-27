// A set of tapes that the table 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- seems to come back to without halting.
//
// All tapes are taken when E reads a 0: left cells L, the 0, right cells R. A tape is in the set if
//  R = 1 and a list of digits: a sea (01)^w, then 0001 (0), 0011 (1) or 0010 (2); the last digit (the top) is 2.
//  L is empty, or 1, or seas (10)^k, k >= 1, with a break after each: inside 11, 0, 1 or 011; the last one 1, 11 or 111.
//    A break 0, 1 or 011 stands behind the first sea or after a break 11, a break 0 is not followed by the last break 1 or 11,
//    a break 1 or 011 is not followed by the last break 11. A sea before 0, 1, 011 or a last 11 has k >= 2, and so has
//    the first sea. Between 0 and a last 111 the sea may be empty.
//  Parity: left of each break 0, 1, 011 and of a last 11, the number of pairs 10 plus the number of walls 11 is even
//    (a break 011 counts as a wall for the breaks after it).
//  Inequality: read L from the right. D is the sum of the seas, each divided by 3 for every 11 (or last 11, 111) to its right,
//    up to the first break 0, 1 or 011; a break 0 adds one more pair at its place. V_i is the number shown by the digits up to
//    place i. For every digit below the top that is not 0: V_i <= D + 1 (last break 1), D (last break 111), 0 (last break 11 or L
//    empty), 1 (L = 1).
//
//   turnset SEED TAPES SEAMAX      draws random tapes of the set, runs each until it is in the set again, reports halts
//   turnset check < FILE           lines L|R: how many tapes with a digit list on the right are not in the set
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <random>
#include <string>
#include <vector>
typedef long long ll;
typedef long double ld;
static const char *TABLE[6] = {"1RB1RF", "1RC0RA", "1LD1RE", "1LE0LE", "0RA0LD", "0RB---"};
struct Digit { ll w; int d; };

static bool read_right(const std::string &R, std::vector<Digit> &o) {
    o.clear();
    if (R.empty() || R[0] != '1') return false;
    auto at = [&](size_t i) { return i < R.size() ? R[i] : '0'; };
    ll w = 0;
    for (size_t i = 1; i < R.size();) {
        if (at(i) == '0' && at(i + 1) == '1') { w++; i += 2; continue; }
        if (at(i) == '1' || (at(i + 2) == '0' && at(i + 3) == '0')) return false;
        o.push_back({w, at(i + 2) == '0' ? 0 : at(i + 3) == '1' ? 1 : 2});
        w = 0; i += 4;
    }
    return !w && !o.empty() && o.back().d == 2;
}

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

static bool in_set(const std::string &L, const std::vector<Digit> &o) {
    ld cap = capacity(L), V = 0, q = 1;
    if (cap < 0) return false;
    for (size_t i = 0; i + 1 < o.size(); i++, q *= 3) { V += o[i].d * q; if (o[i].d && V > cap + 1e-12L) return false; }
    return true;
}

int main(int argc, char **argv) {
    std::vector<Digit> o;
    if (argc == 2 && !strcmp(argv[1], "check")) {
        ll n = 0, out = 0;
        for (std::string s; getline(std::cin, s);) {
            size_t p = s.find('|');
            if (read_right(s.substr(p + 1), o)) { n++; out += !in_set(s.substr(0, p), o); }
        }
        printf("%lld tapes with a digit list, %lld not in the set\n", n, out);
        return 0;
    }
    if (argc < 4) { fprintf(stderr, "turnset SEED TAPES SEAMAX | turnset check\n"); return 1; }
    std::mt19937_64 g(atoi(argv[1]));
    ll tapes = atoll(argv[2]), made = 0, once = 0, later = 0, halts = 0, cut = 0; int seamax = atoi(argv[3]), most = 0;
    auto U = [&](int n) { return (int)(g() % n); };
    static const char *inner[] = {"11", "11", "11", "0", "0", "1", "011"}, *end[] = {"1", "1", "1", "111", "11"},
                      *digit[] = {"0001", "0011", "0010"};
    while (made < tapes) {
        std::string L;
        int kind = U(20);
        if (kind == 1) L = "1";
        if (kind > 1) for (int j = U(5); j >= 0; j--) {
            int most_sea[] = {1, 2, 4, 10, seamax};
            for (int k = U(8) ? 1 + U(most_sea[U(5)]) : 0; k > 0; k--) L += "10";
            L += j ? inner[U(7)] : end[U(5)];
        }
        ld cap = capacity(L);
        if (cap < 0) continue;
        std::string R = "1"; ld V = 0, q = 1; bool full = U(3);
        for (int j = 1 + U(6); j > 0; j--, q *= 3) {
            static const int widths[] = {0, 0, 1, 2, 3, 7};
            for (int w = U(20) ? widths[U(6)] : U(seamax); w > 0; w--) R += "01";
            int d = 0; while (d < 2 && V + (d + 1) * q <= cap) d++;
            if (!full) d = U(d + 1);
            V += d * q; R += digit[d];
        }
        for (int w = U(4); w > 0; w--) R += "01";
        R += "001";
        made++;
        std::string l = L, r(R.rbegin(), R.rend());          // both with the cell next to the head last
        char a = '0'; int s = 4, turns = 0; ll t = 0;
        for (;; t++) {
            if (t && s == 4 && a == '0') {
                std::string right(r.rbegin(), r.rend());
                while (!right.empty() && right.back() == '0') right.pop_back();
                size_t p = l.find('1');
                if (read_right(right, o)) { turns++; if (in_set(p == std::string::npos ? "" : l.substr(p), o)) { (turns > 1 ? later : once)++; break; } }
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
    printf("%lld tapes: %lld in the set at the next digit list, %lld later (at most %d digit lists), %lld halt, %lld cut off\n",
           made, once, later, most, halts, cut);
}
