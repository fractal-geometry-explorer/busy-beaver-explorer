// Runs through long rows of sizes, numbers up to 2^120.   g++ -O2 -DBIG -o window window.cpp
//   window on < sizes     for each size h (first word of a line): does the machine halt from it, and does the merged
//                         run of the 1,000 starts from h - 8000 on hit it?
//   window row H W S      all starts H - W .. H - W + S - 1: how many of them reach H, where they have merged
//   window tail SEED N    N random sizes between 2^77 and 2^78: how the gain f(n) - n and the jumps are spread
#include "bmap.h"
#include <iostream>
#include <random>
#include <set>
#include <string>
#include <vector>
static Num rd(const std::string &s) { Num x = 0; for (char c : s) x = x * 10 + (c - '0'); return x; }
struct Row { bool reached, only; ll merged, gain, jumps, halted, never; };
static Row row(Num h, ll W, ll S) {
    std::set<Num> q; for (Num x = h - W; x < h - W + S; x++) q.insert(x);
    Row r = {0, 0, -1, 0, 0, 0, 0};
    while (!q.empty() && *q.begin() < h) {
        Num x = *q.begin(); if (q.size() == 1 && r.merged < 0) r.merged = h - x;
        q.erase(q.begin()); ll st = 0; Num y = fnum(x, 100000000, &st); if (st > r.jumps) r.jumps = st;
        if (y < 0) { (y == -1 ? r.halted : r.never)++; continue; }
        if (y - x > r.gain) r.gain = y - x;
        q.insert(y);
    }
    r.reached = q.count(h); r.only = r.reached && q.size() == 1; return r;
}
int main(int c, char **v) {
    std::string mode = c > 1 ? v[1] : "", s;
    if (mode == "on") {
        while (std::getline(std::cin, s)) {
            s = s.substr(0, s.find(' ')); Num h = rd(s); if (h < 200000) continue;
            bool halt = fnum(h, 100000000) == -1; Row r = row(h, 8000, 1000);
            printf("%s %s %s\n", s.c_str(), halt ? "halts" : "DOES NOT HALT", r.only && !r.halted ? "ON THE RUN" : r.halted ? "(the run halts earlier)" : "missed");
        }
    } else if (mode == "row") {
        Row r = row(rd(v[2]), atoll(v[3]), atoll(v[4]));
        printf("%s; one run from H - %lld on; largest gain %lld, most jumps %lld; %lld halt before H, %lld never come back\n",
               r.only ? "every start reaches H" : r.reached ? "some starts reach H" : "H is missed", r.merged, r.gain, r.jumps, r.halted, r.never);
    } else {
        std::mt19937_64 g(atoi(v[2])); ll N = atof(v[3]), mg = 0, mj = 0, bad = 0; double sum = 0; std::vector<ll> G(1000);
        Num base = (Num)1 << 77;
        for (ll i = 0; i < N; i++) {
            Num hi = g(), n = base + ((hi << 64 | g()) & (base - 1)); ll st = 0; Num y = fnum(n, 100000000, &st);
            if (y <= n) { bad++; continue; }
            ll a = y - n; sum += a; if (a > mg) mg = a; if (st > mj) mj = st; G[a / 25 < 999 ? a / 25 : 999]++;
        }
        printf("%lld sizes, %lld without a next size; mean gain %.2f, largest %lld, most jumps %lld\ngain at least", N, bad, sum / N, mg, mj);
        for (int i = 999; i > 0; i--) G[i - 1] += G[i];
        for (int i = 0; i < 1000 && G[i]; i++) printf(" %d:%lld", 25 * i, G[i]);
        puts("");
    }
}
