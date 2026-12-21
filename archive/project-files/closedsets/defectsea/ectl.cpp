// ectl.cpp: closed tape language search (C++ port of ectl.py / fctl.py idea).
// Side automaton state = (window of K cells nearest the head, H=2 marks blank; f = distance mod MOD from the nearest cell
// to the nearest pair of equal adjacent non-blank cells outward, MOD = none; [left side only, if Z>0: z = the first Z cells
// after the blank, n = length (capped Z + len mod P)]).  usage: ectl MACHINE K MOD ZL ZR [P] [MAXROUNDS]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <deque>
#include <array>
using namespace std;
static int K, MOD, Zs[2], P = 6;
static int TW[8][2], TD[8][2], TS[8][2], NS;
// state string layout: [0..K) window, [K] f, [K+1] n, [K+2..] z
static string canonw(string w) { for (int i = K - 1; i > 0; i--) if (w[i] == 2 && w[i-1] == 0) w[i-1] = 2; return w; }
static int BQ = 1; // beyond-region consistency check on
static string blank(int side) { string s(K, 2); s.push_back((char)MOD); if (BQ) { s.push_back(2); s.push_back(0); s.push_back((char)MOD); s.push_back(0); } s.push_back(0); if (Zs[side]) s.push_back(0); return s; }
static int ZC = 0, MZ = 0; // left-zone cells, cap for the zone count on the right
static string push(int x, const string &st, int side, int zflag = 0) {
    int Z = Zs[side];
    string w1 = st.substr(0, K); int f1 = st[K];
    string w = canonw(string(1, (char)x) + w1.substr(0, K - 1));
    if (w[0] == 2) return blank(side);
    int f;
    if (w1[0] != 2 && w1[0] == x) f = 0; else if (f1 == MOD) f = MOD; else f = (f1 + 1) % MOD;
    string r = w; r.push_back((char)f);
    int o = K + 1;
    if (BQ) {
        int bv = st[o], bl = st[o+1], d = st[o+2], dirty = st[o+3];
        int c = w1[K - 1];
        int exempt = 0;
        if (Z) { int n1x = (unsigned char)st[o + 5]; if (n1x < Z) exempt = 1; }
        if (side == 1 && (unsigned char)st[o + 4] >= K) exempt = 1;
        if (c == 2) { bv = 2; bl = 0; d = MOD; dirty = 0; }
        else if (c == bv) { if (bl < 4) bl++; if (d != MOD) d = (d + 1) % MOD; }
        else {
            if (bl >= 2) { if (!exempt && d != MOD && d % MOD != 0) dirty = 1; d = 1 % MOD; }
            else if (d != MOD) d = (d + 1) % MOD;
            bv = c; bl = 1;
        }
        r.push_back((char)bv); r.push_back((char)bl); r.push_back((char)d); r.push_back((char)dirty);
        o += 4;
    }
    { int m1 = (unsigned char)st[o]; int m = (side == 1 && zflag) ? min(m1 + 1, MZ) : 0; r.push_back((char)m); o += 1; }
    if (!Z) return r;
    int n1 = (unsigned char)st[o]; string z1 = st.substr(o + 1);
    int n = n1 < Z ? n1 + 1 : Z + (n1 - Z + 1) % P;
    string z = (n1 < Z && getenv("ZZ")) ? string(1, (char)x) + z1 : z1;
    r.push_back((char)n); r += z; return r;
}
struct Side {
    int side; vector<string> st; unordered_map<string,int> idx;
    vector<vector<pair<int,int>>> pops; // q -> (x, q') with push(x, st[q']) == st[q]
    int add(const string &s) { auto it = idx.find(s); if (it != idx.end()) return it->second; int i = st.size(); st.push_back(s); idx[s] = i; return i; }
    void build() {
        pops.assign(st.size(), {});
        for (int j = 0; j < (int)st.size(); j++) for (int x = 0; x < 2; x++) for (int zf = 0; zf < (side ? 2 : 1); zf++) {
            string p = push(x, st[j], side, zf); auto it = idx.find(p);
            if (it != idx.end() && (p[0] == 2 ? 0 : p[0]) == x) { bool dup = false; for (auto &e : pops[it->second]) if (e.first == x && e.second == j) dup = true; if (!dup) pops[it->second].push_back({x, j}); }
        }
        int b = idx[blank(side)]; // blank accepts: popping 0 stays blank
        bool has = false; for (auto &e : pops[b]) if (e.first == 0 && e.second == b) has = true;
        if (!has) pops[b].push_back({0, b});
    }
};
int main(int argc, char **argv) {
    const char *m = argv[1]; K = atoi(argv[2]); MOD = atoi(argv[3]); Zs[0] = atoi(argv[4]); Zs[1] = atoi(argv[5]);
    if (argc > 6) P = atoi(argv[6]); ZC = getenv("ZC") ? atoi(getenv("ZC")) : 0; MZ = ZC + K + 2; if (MZ > 250) MZ = 250; int maxr = argc > 7 ? atoi(argv[7]) : 100000;
    NS = (strlen(m) + 1) / 7;
    for (int s = 0; s < NS; s++) for (int y = 0; y < 2; y++) { const char *t = m + 7 * s + 3 * y;
        if (t[2] == '-') TS[s][y] = -1; else { TW[s][y] = t[0] - '0'; TD[s][y] = t[1] == 'R' ? 1 : -1; TS[s][y] = t[2] - 'A'; } }
    Side L, R; L.side = 0; R.side = 1; L.add(blank(0)); R.add(blank(1));
    for (int rnd = 0; rnd < maxr; rnd++) {
        L.build(); R.build();
        // configs (s, ql, qr): qr = right state with head cell included
        auto key = [](int s, int a, int b) { return ((long long)s << 58) ^ ((long long)a << 29) ^ b; };
        unordered_set<long long> seen; deque<array<int,3>> todo; unordered_map<long long, long long> par;
        int ql0 = L.idx[blank(0)], qr0 = R.idx[blank(1)];
        seen.insert(key(0, ql0, qr0)); todo.push_back({0, ql0, qr0});
        vector<pair<int,string>> need; vector<long long> needsrc; unordered_set<string> needs[2];
        long long halts = 0; vector<array<int,3>> haltc;
        while (!todo.empty()) {
            auto c = todo.front(); todo.pop_front(); int s = c[0], ql = c[1], qr = c[2];
            for (auto &e : R.pops[qr]) {
                int x = e.first, qr2 = e.second;
                if (TS[s][x] < 0) { halts++; if (haltc.size() < 5) haltc.push_back({s, ql, qr}); continue; }
                int w = TW[s][x], d = TD[s][x], s2 = TS[s][x];
                vector<array<int,3>> outs;
                if (d == 1) {
                    string p = push(w, L.st[ql], 0); auto it = L.idx.find(p);
                    if (it == L.idx.end()) { if (needs[0].insert(p).second) { need.push_back({0, p}); needsrc.push_back(key(s,ql,qr)); } continue; }
                    outs.push_back({s2, it->second, qr2});
                } else {
                    int lenL = Zs[0] ? (unsigned char)L.st[ql][K + 6] : 1000; string p1 = push(w, R.st[qr2], 1, lenL < ZC); auto it1 = R.idx.find(p1);
                    if (it1 == R.idx.end()) { if (needs[1].insert(p1).second) { need.push_back({1, p1}); needsrc.push_back(key(s,ql,qr)); } continue; }
                    for (auto &e2 : L.pops[ql]) {
                        int lenL2 = Zs[0] ? (unsigned char)L.st[e2.second][K + 6] : 1000; string p0 = push(e2.first, p1, 1, lenL2 < ZC); auto it0 = R.idx.find(p0);
                        if (it0 == R.idx.end()) { if (needs[1].insert(p0).second) { need.push_back({1, p0}); needsrc.push_back(key(s,ql,qr)); } continue; }
                        outs.push_back({s2, e2.second, it0->second});
                    }
                }
                for (auto &o : outs) {
                    if (getenv("XCHK")) {
                        const string &a = L.st[o[1]], &b = R.st[o[2]];
                        int dL = a[K + 3], dR = b[K + 3];
                        bool exL = Zs[0] && (unsigned char)a[K + 6] < Zs[0];
                        bool exR = (unsigned char)b[K + 5] >= K || (Zs[1] && (unsigned char)b[K + 6] < Zs[1]);
                        if (dL != MOD && dR != MOD && !exL && !exR && (2 * K + dL + dR + 3) % MOD != 0) {
                            printf("UNCLOSED: cross-side lattice mismatch dL %d dR %d, round %d\n", dL, dR, rnd);
                            long long k = key(s, ql, qr); vector<long long> ch; while (1) { ch.push_back(k); auto it = par.find(k); if (it == par.end()) break; k = it->second; }
                            for (int i = 0; i < (int)ch.size() && i < 30; i++) { long long kk = ch[i]; int s_ = kk >> 58, a2 = (kk >> 29) & ((1<<29)-1), b2 = kk & ((1<<29)-1); string lw = L.st[a2].substr(0,K), rw = R.st[b2].substr(0,K); string ls(lw.rbegin(), lw.rend()); for (char &c : ls) c = "01#"[(int)c]; for (char &c : rw) c = "01#"[(int)c]; printf("%4d %s %c>%s dL%d dR%d\n", i, ls.c_str(), 'A'+s_, rw.c_str(), L.st[a2][K+3], R.st[b2][K+3]); }
                            return 0;
                        }
                    }
                    if (seen.insert(key(o[0], o[1], o[2])).second) { todo.push_back(o); par[key(o[0],o[1],o[2])] = key(s,ql,qr); } }
            }
        }
        fprintf(stderr, "round %d: L %zu R %zu configs %zu need %zu halts %lld\n", rnd, L.st.size(), R.st.size(), seen.size(), need.size(), halts);
        if (need.empty()) {
            printf("K=%d MOD=%d ZL=%d ZR=%d: L %zu R %zu configs %zu halting %lld -> %s\n", K, MOD, Zs[0], Zs[1], L.st.size(), R.st.size(), seen.size(), halts, halts ? "FAIL" : "NONHALT");
            if (getenv("TRACE") && !haltc.empty()) { auto h = haltc[0]; long long k = key(h[0],h[1],h[2]); vector<long long> ch; while (1) { ch.push_back(k); auto it = par.find(k); if (it == par.end()) break; k = it->second; }
                for (int i = (int)ch.size()-1; i >= 0 && i >= (int)ch.size()-1-100000; i--) { long long kk = ch[i]; int s_ = kk >> 58, a = (kk >> 29) & ((1<<29)-1), b = kk & ((1<<29)-1);
                    if (i > 60) continue;
                    string lw = L.st[a].substr(0,K), rw = R.st[b].substr(0,K); string ls(lw.rbegin(), lw.rend());
                    for (char &c : ls) c = "01#"[(int)c]; for (char &c : rw) c = "01#"[(int)c];
                    printf("%4d %s %c>%s  Lf%d d%d Rf%d d%d\n", i, ls.c_str(), 'A'+s_, rw.c_str(), L.st[a][K], BQ?L.st[a][K+4]:0, R.st[b][K], BQ?R.st[b][K+4]:0); } }
            for (auto &h : haltc) { printf("  halt %c left ", 'A' + h[0]); for (int i = 0; i < K; i++) putchar("01#"[(int)L.st[h[1]][i]]); printf(" f%d dirty%d", L.st[h[1]][K], L.st[h[1]][K+4]); if (Zs[0]) { printf(" n%d z", L.st[h[1]][K+6]); for (size_t i = K+7; i < L.st[h[1]].size(); i++) putchar('0'+L.st[h[1]][i]); } printf(" right "); for (int i = 0; i < K; i++) putchar("01#"[(int)R.st[h[2]][i]]); printf(" f%d dirty%d\n", R.st[h[2]][K], R.st[h[2]][K+4]); }
            return 0;
        }
        for (size_t ni = 0; ni < need.size(); ni++) { auto &n = need[ni]; if (getenv("STRICT") && n.second[K+4]) {
                { long long k = needsrc[ni]; vector<long long> ch; while (1) { ch.push_back(k); auto it = par.find(k); if (it == par.end()) break; k = it->second; }
                  for (int i = 0; i < (int)ch.size() && i < 40; i++) { long long kk = ch[i]; int s_ = kk >> 58, a = (kk >> 29) & ((1<<29)-1), b = kk & ((1<<29)-1); string lw = L.st[a].substr(0,K), rw = R.st[b].substr(0,K); string ls(lw.rbegin(), lw.rend()); for (char &c : ls) c = "01#"[(int)c]; for (char &c : rw) c = "01#"[(int)c]; printf("%4d %s %c>%s\n", i, ls.c_str(), 'A'+s_, rw.c_str()); } } printf("UNCLOSED: needs off-lattice %s state, round %d\n", n.first?"right":"left", rnd); string w=n.second.substr(0,K); for(char&c:w)c="01#"[(int)c]; printf("  window %s\n", w.c_str()); return 0; } (n.first ? R : L).add(n.second); }
    }
    printf("LIMIT\n");
}
