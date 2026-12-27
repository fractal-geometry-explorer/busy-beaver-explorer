// Travelling patterns that return after P rounds, searched from the far end to the left.
// Is there a tape T, endless to the left and regular (I O O O ...) from some position on, that P rounds turn into T moved right by V words?
// Node: the last V letters of T and, for each of the P rounds, the state (x / 1 / 1 I / dead) and debt in which the defect stands there.
// One step to the left: the letter t is known, the earlier states are guessed, and the output of round P is the letter V places further left.
// Exhaustive for debts LO..DH: all nodes reachable from the regular far end; then nodes without an endless past are removed.
//   ./multi P V DH [CAP]    CAP > 0: relaxed debt, any even number 2..CAP (plus 1 in state 1) after every L
// build: g++ -O2 -std=c++17 -o multi c/multi.cpp
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long U;
const int LO = -8;
static const bool ANY = getenv("ANY");               // ANY=1: alive in at least one of the rounds (default: in every round)
int P, V, DH, CAP, ND, NS;
struct Pre { int s, w; };                                   // earlier state, letter written
vector<vector<Pre>> inv[3];                                 // inv[letter read][later state]
static int dig(int v, int& d) { int n = v - d, r = n & 1; d = -((n - r) / 2); return r; }
static int code(int m, int d) { return m * ND + d - LO; }

static void build() {
    for (int u0 = 0; u0 < 3; u0++) {
        inv[u0].assign(NS, {});
        for (int m0 = 0; m0 < 4; m0++) for (int d0 = LO; d0 <= DH; d0++) {
            int m = m0, d = d0, u = u0, w; bool fresh = false;
            if (m == 1 && u == 2) { d += 1; u = 0; m = 0; }                         // 1 L -> x O
            if (m == 3) { if (u == 2) { d *= 2; w = 2; } else w = dig(u, d); }
            else if (m == 2) { if (u == 0) { w = 2; d = 2 * d - 2; m = 3; } else { w = dig(1, d); if (u == 1) { d -= 1; m = 1; } else { d -= 2; m = 0; } } }
            else if (u == 0) { d += 1; w = dig(0, d); }
            else if (m == 0) { w = 2; fresh = true; if (u == 1) { d = 2 * d + 1; m = 1; } else d *= 2; }
            else { d += 1; w = dig(0, d); m = 2; }
            if (fresh && CAP) { for (int e = 2; e <= CAP; e += 2) inv[u0][code(m, e + (m == 1))].push_back({code(m0, d0), w}); }
            else if (d >= LO && d <= DH) inv[u0][code(m, d)].push_back({code(m0, d0), w});
        }
    }
}

struct Set {                                                // open addressing, key 0 = empty
    vector<U> k; U mask, n = 0;
    Set() : k(1 << 16), mask((1 << 16) - 1) {}
    static U h(U x) { x ^= x >> 31; x *= 0x9E3779B97F4A7C15ULL; return x ^ x >> 29; }
    U find(U x) const { U i = h(x) & mask; while (k[i] && k[i] != x) i = (i + 1) & mask; return i; }
    bool add(U x) {
        U i = find(x); if (k[i]) return false;
        k[i] = x;
        if (++n * 3 > mask * 2) { vector<U> o(k.size() * 2); o.swap(k); mask = k.size() - 1; for (U y : o) if (y) k[find(y)] = y; }
        return true;
    }
};

int main(int c, char** a) {
    P = atoi(a[1]); V = atoi(a[2]); DH = atoi(a[3]); CAP = c > 4 ? atoi(a[4]) : 0; ND = DH - LO + 1; NS = 4 * ND;
    U LIM = c > 5 ? atoll(a[5]) : 150000000; build();
    U W = 1; for (int i = 0; i < V; i++) W *= 3;
    U SS = 1; for (int i = 0; i < P; i++) SS *= NS;
    if ((double)W * SS > 1.8e19) { puts("too large"); return 1; }
    // window value h = sum t_{j-V+i} 3^i, so the last letter is the highest digit; key = h * SS + states + 1
    auto back = [&](U key, auto f) {
        U z = key - 1, st = z % SS, h = z / SS; int t = h / (W / 3); U rest = (h % (W / 3)) * 3;
        int s[8]; for (int i = 0; i < P; i++) { s[i] = st % NS; st /= NS; }
        auto rec = [&](auto& self, int i, int u, U acc, U mul) -> void {
            if (i == P) { f((rest + u) * SS + acc + 1); return; }
            for (const Pre& p : inv[u][s[i]]) self(self, i + 1, p.w, acc + mul * p.s, mul * NS);
        };
        rec(rec, 0, t, 0, 1);
    };
    auto alive = [&](U key) { U st = (key - 1) % SS; for (int i = 0; i < P; i++) { if (int(st % NS) / ND == 3) { if (!ANY) return false; } else if (ANY) return true; st /= NS; } return !ANY; };
    U h = 0, pw = 1; for (int i = 0; i < V; i++) { if (i % 4 == 0) h += pw; pw *= 3; }
    U st = 0, mul = 1; for (int i = 0; i < P; i++) { st += mul * code(3, 0); mul *= NS; }
    Set S; vector<U> todo{h * SS + st + 1}; S.add(todo[0]); vector<U> al; U n = 0;
    while (!todo.empty()) {
        U q = todo.back(); todo.pop_back(); n++; if (alive(q)) al.push_back(q);
        back(q, [&](U r) { if (S.add(r)) todo.push_back(r); });
        if (S.n > LIM) { printf("P=%d V=%d debt %d..%d: stopped at %llu nodes, %zu with the defect alive in every round\n", P, V, LO, DH, S.n, al.size()); return 2; }
    }
    // alive in every round is kept by steps to the left; remove nodes from which no endless walk to the left exists
    size_t m = al.size(), left = m; U was = 0;
    Set A; for (U q : al) A.add(q);
    vector<int> out(A.k.size(), 0); vector<char> gone(A.k.size(), 0);
    for (int round = 1; left != was; round++) {
        was = left; size_t k = 0;
        for (size_t i = 0; i < al.size(); i++) { bool ok = false; back(al[i], [&](U r) { U j = A.find(r); if (A.k[j] && !gone[j]) ok = true; }); if (ok) al[k++] = al[i]; else gone[A.find(al[i])] = 1; }
        al.resize(k); left = k;
    }
    printf("P=%d V=%d debt %d..%d%s: %llu nodes, defect alive in %zu, of these with an endless past %zu -> %s\n", P, V, LO, DH, CAP ? " relaxed" : "", n, m, left, left ? "PATTERN" : "no pattern");
    if (left && n < 5000000) {                              // print one: 96 letters into the endless past, then the way to the far end
        unordered_map<U, U> next; U z = h * SS + st + 1; next[z] = 0; deque<U> Q{z}; U q = 0;
        while (!Q.empty()) { U x = Q.front(); Q.pop_front(); U i = A.find(x); if (A.k[i] && !gone[i]) { q = x; break; } back(x, [&](U r) { if (next.emplace(r, x).second) Q.push_back(r); }); }
        string l, r; U y = q; for (int i = 0; i < 96; i++) { l += "OIL"[(y - 1) / SS / (W / 3)]; U nx = 0; back(y, [&](U b) { U j = A.find(b); if (A.k[j] && !gone[j]) nx = b; }); y = nx; }
        reverse(l.begin(), l.end()); for (U x = next[q]; x; x = next[x]) r += "OIL"[(x - 1) / SS / (W / 3)];
        printf("  ...%s | %s  entries:", l.c_str(), r.c_str()); U e = (y - 1) % SS; for (int i = 0; i < P; i++) { printf(" (%d,%d)", int(e % NS) / ND, int(e % NS) % ND + LO); e /= NS; } puts("");
    }
}
