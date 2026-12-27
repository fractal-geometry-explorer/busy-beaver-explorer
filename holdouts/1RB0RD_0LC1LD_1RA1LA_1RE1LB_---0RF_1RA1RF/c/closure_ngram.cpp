// Closure test with a learned left part for 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF.
// A port of py/closure_ngram.py (same abstract tapes, same rules); see that file and the README.
//   g++ -O2 -std=c++17 -o closure_ngram closure_ngram.cpp
//   ./closure_ngram N W P M0 MAXSTATES [lines of the failing path]
#include <bits/stdc++.h>
using namespace std;
typedef vector<unsigned char> Toks;   // 0,1 cells; 'G','L','R','Z'; block = 128 + 2*m + parity
static const char* MACH = "1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF";
struct Tr { int w, d, q; bool halt; } TT[6][2];
int N_, W_, P_, M0_, MMIN_ = 2; size_t MAXSTATES;
unordered_set<uint32_t> S; unordered_set<uint64_t> PS, SS; bool changed = false;
vector<Toks> ZONES; set<Toks> ZSET;
struct FailEx { string msg; };
inline bool isB(unsigned char t) { return t >= 128; }
inline int bm(unsigned char t) { return (t - 128) >> 1; }
inline int bp(unsigned char t) { return (t - 128) & 1; }
inline unsigned char mkB(int m, int par) { return (unsigned char)(128 + 2 * m + par); }
uint32_t pack(const vector<int>& v, int a, int len) { uint32_t x = 0; for (int i = 0; i < len; i++) x = (x << 1) | v[a + i]; return x; }
void add_gram(const vector<int>& w) {
    uint32_t x = pack(w, 0, N_);
    if (S.insert(x).second) {
        changed = true;
        for (int i = 1; i <= N_; i++) { PS.insert(((uint64_t)i << 32) | pack(w, 0, i)); SS.insert(((uint64_t)i << 32) | pack(w, N_ - i, i)); }
    }
}
struct Cfg { Toks t; int h; int q; };
Cfg enter(Toks t, int i, int d, int q) {
    unsigned char c = t[i];
    if (c == 0 || c == 1) return {t, i, q};
    if (c == 'L') { t.insert(t.begin() + i + 1, 0); return {t, i + 1, q}; }
    if (c == 'R') { t.insert(t.begin() + i, 0); return {t, i, q}; }
    if (!isB(c)) throw FailEx{"internal: head met an abstract token"};
    int m = bm(c), par = bp(c);
    if (d > 0 && q == 5) return enter(t, i + 1, d, q);
    if (d < 0 && (q == 1 || q == 3)) return enter(t, i - 1, d, par == 0 ? q : (q == 1 ? 3 : 1));
    if (m - 1 < MMIN_) throw FailEx{"block too small"};
    unsigned char nb = mkB(m - 1, 1 - par);
    if (d > 0) { t[i] = nb; t.insert(t.begin() + i, 1); return {t, i, q}; }
    t[i] = 1; t.insert(t.begin() + i, nb); return {t, i + 1, q};
}
vector<int> ctx_right(const Toks& t, int i, int n) {
    vector<int> o;
    while ((int)o.size() < n && i < (int)t.size()) {
        unsigned char c = t[i];
        if (c == 0 || c == 1) { o.push_back(c); i++; }
        else if (c == 'R') { while ((int)o.size() < n) o.push_back(0); }
        else if (isB(c)) { int k = min(bm(c), n - (int)o.size()); while (k-- > 0) o.push_back(1); break; }
        else break;
    }
    return o;
}
vector<int> ctx_left(const Toks& t, int i, int n) {
    vector<int> o;
    while ((int)o.size() < n && i >= 0) {
        unsigned char c = t[i];
        if (c == 0 || c == 1) { o.push_back(c); i--; }
        else if (c == 'L') { while ((int)o.size() < n) o.push_back(0); }
        else break;
    }
    reverse(o.begin(), o.end()); return o;
}
bool junction_ok(const vector<int>& y, int c, const vector<int>& x) {
    vector<int> w = y; w.push_back(c); w.insert(w.end(), x.begin(), x.end());
    int pos = y.size();
    for (int s = max(0, pos - N_ + 1); s <= min(pos, (int)w.size() - N_); s++)
        if (!S.count(pack(w, s, N_))) return false;
    return true;
}
int findB(const Toks& t) { for (int k = 0; k < (int)t.size(); k++) if (isB(t[k])) return k; return -1; }
void normalize(Toks toks, int h, int q, vector<Cfg>& out) {
    int n = N_;
    while (true) {
        int b = findB(toks); if (b < 0) break;
        int m = bm(toks[b]), par = bp(toks[b]);
        if (b + 1 < (int)toks.size() && toks[b + 1] == 1 && h != b + 1) { toks[b] = mkB(m + 1, 1 - par); toks.erase(toks.begin() + b + 1); if (h > b) h--; continue; }
        if (b > 0 && toks[b - 1] == 1 && h != b - 1) { toks[b] = mkB(m + 1, 1 - par); toks.erase(toks.begin() + b - 1); if (h > b - 1) h--; continue; }
        break;
    }
    { int b = findB(toks); if (b >= 0 && bm(toks[b]) > M0_) toks[b] = mkB(M0_, bp(toks[b])); }
    vector<pair<Toks, int>> work, done; work.push_back({toks, h});
    while (!work.empty()) {
        auto cur = work.back(); work.pop_back();
        Toks& t = cur.first; int hh = cur.second; int b = findB(t); int g = -1;
        for (int k = 0; k < (int)t.size(); k++) if (t[k] == 'G' && (abs(k - hh) <= W_ || (b >= 0 && 0 < b - k && b - k <= P_))) { g = k; break; }
        if (g < 0) { done.push_back(cur); continue; }
        if (g > hh) {
            vector<int> x = ctx_left(t, g - 1, n - 1);
            for (int c = 0; c < 2; c++) {
                vector<int> xc = x; xc.push_back(c);
                if (!SS.count(((uint64_t)xc.size() << 32) | pack(xc, 0, xc.size()))) continue;
                { Toks t2(t.begin(), t.begin() + g); t2.push_back(c); t2.push_back('G'); t2.insert(t2.end(), t.begin() + g + 1, t.end()); work.push_back({t2, hh}); }
                if (t[g + 1] == 'Z') {
                    for (auto& z : ZONES) if (junction_ok(x, c, ctx_right(z, 0, n - 1))) { Toks t2(t.begin(), t.begin() + g); t2.push_back(c); t2.insert(t2.end(), z.begin(), z.end()); work.push_back({t2, hh}); }
                } else {
                    if (junction_ok(x, c, ctx_right(t, g + 1, n - 1))) { Toks t2(t.begin(), t.begin() + g); t2.push_back(c); t2.insert(t2.end(), t.begin() + g + 1, t.end()); work.push_back({t2, hh}); }
                }
            }
        } else {
            vector<int> x = ctx_right(t, g + 1, n - 1);
            for (int c = 0; c < 2; c++) {
                vector<int> cx; cx.push_back(c); cx.insert(cx.end(), x.begin(), x.end());
                if (!PS.count(((uint64_t)cx.size() << 32) | pack(cx, 0, cx.size()))) continue;
                { Toks t2(t.begin(), t.begin() + g); t2.push_back('G'); t2.push_back(c); t2.insert(t2.end(), t.begin() + g + 1, t.end()); work.push_back({t2, hh + 1}); }
                if (junction_ok(ctx_left(t, g - 1, n - 1), c, x)) { Toks t2(t.begin(), t.begin() + g); t2.push_back(c); t2.insert(t2.end(), t.begin() + g + 1, t.end()); work.push_back({t2, hh}); }
            }
        }
    }
    for (auto& dn : done) {
        Toks t = dn.first; int hh = dn.second; int b = findB(t);
        while (t.size() > 1 && t[1] == 0 && !(abs(1 - hh) <= W_ || (b >= 0 && 1 >= b - P_))) { t.erase(t.begin() + 1); hh--; if (b >= 0) b--; }
        int NN = t.size();
        vector<char> keep(NN);
        for (int k = 0; k < NN; k++) keep[k] = abs(k - hh) <= W_ || (b >= 0 && k >= b - P_) || t[k] == 'Z';
        auto cell = [&](int k) -> int { if (k <= 0) return 0; if (k >= NN) return 0; unsigned char c = t[k]; if (c == 0 || c == 1) return c; if (c == 'R') return 0; return -1; };
        Toks res; int nh = -1; int k = 0;
        while (k < NN) {
            unsigned char c = t[k];
            if ((c == 0 || c == 1) && !keep[k]) {
                int j = k; while (j < NN && (t[j] == 0 || t[j] == 1) && !keep[j]) j++;
                vector<int> w(n);
                for (int s = k - n + 1; s < j; s++) {
                    bool ok = true;
                    for (int z = 0; z < n; z++) { int v = cell(s + z); if (v < 0) { ok = false; break; } w[z] = v; }
                    if (ok) add_gram(w);
                }
                if (!(res.size() && res.back() == 'G')) res.push_back('G');
                k = j; continue;
            }
            if (k == hh) nh = res.size();
            if (c == 'G' && res.size() && res.back() == 'G') { k++; continue; }
            res.push_back(c); k++;
        }
        int b2 = findB(res);
        if (b2 >= 0) {
            int g = -1; for (int z = nh + 1; z < b2; z++) if (res[z] == 'G') { g = z; break; }
            if (g >= 0) {
                Toks z(res.begin() + g + 1, res.end());
                if (ZSET.insert(z).second) { ZONES.push_back(z); changed = true; }
                res.resize(g + 1); res.push_back('Z');
            }
        }
        out.push_back({res, nh, q});
    }
}
string key(const Cfg& c) { string s(c.t.begin(), c.t.end()); s.push_back((char)c.h); s.push_back((char)c.q); return s; }
Cfg unkey(const string& s) { Cfg c; c.t.assign(s.begin(), s.end() - 2); c.h = (unsigned char)s[s.size() - 2]; c.q = s[s.size() - 1]; return c; }
string show(const Cfg& c) {
    string o;
    for (int k = 0; k < (int)c.t.size(); k++) {
        unsigned char t = c.t[k]; string x;
        if (t == 'L' || t == 'R') x = "0^inf"; else if (t == 'G') x = "*"; else if (t == 'Z') x = "[zone]";
        else if (isB(t)) x = "[1^>=" + to_string(bm(t)) + (bp(t) ? " odd]" : " even]"); else x = to_string((int)t);
        if (k == c.h) x = string(1, "ABCDEF"[c.q]) + ">" + x;
        o += x + " ";
    }
    return o;
}
int main(int argc, char** argv) {
    N_ = atoi(argv[1]); W_ = atoi(argv[2]); P_ = atoi(argv[3]); M0_ = atoi(argv[4]); MAXSTATES = atoll(argv[5]);
    int lines = argc > 6 ? atoi(argv[6]) : 30;
    for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) {
        const char* x = MACH + 7 * i + 3 * b;
        if (x[0] == '-') TT[i][b] = {0, 0, 0, true}; else TT[i][b] = {x[0] - '0', x[1] == 'R' ? 1 : -1, x[2] - 'A', false};
    }
    // start: the real run at its first wall visit after step 200,000
    Toks t0; int h0 = 0;
    {
        const int OFF = 1 << 20; vector<char> t(2 * OFF, 0); long p = OFF, lo = OFF, hi = OFF; int q = 0; long n = 0;
        while (true) {
            Tr tr = TT[q][(int)t[p]]; t[p] = tr.w; p += tr.d; q = tr.q; n++;
            lo = min(lo, p); hi = max(hi, p);
            if (n >= 200000 && q == 5 && t[p] == 1 && t[p - 1] == 0) {
                long e = hi; while (t[e] == 0) e--;
                static const int tail[7] = {0, 1, 0, 1, 1, 1, 1}; bool ok = true;
                for (int i = 0; i < 7; i++) if (t[e - 6 + i] != tail[i]) ok = false;
                if (!ok) continue;
                long be = e - 6, bs = be; while (t[bs - 1] == 1) bs--;
                if (p != bs || be - bs < M0_) continue;
                long l = lo; while (t[l] == 0) l++;
                int NB = be - bs;
                t0.push_back('L'); for (long k = l; k < bs; k++) t0.push_back(t[k]);
                h0 = t0.size(); t0.push_back(1); t0.push_back(mkB(min(NB - 1, 60), (NB - 1) % 2));
                for (long k = be; k <= e; k++) t0.push_back(t[k]);
                t0.push_back('R');
                fprintf(stderr, "start: step %ld block %d\n", n, NB); break;
            }
        }
    }
    vector<string> states; vector<int> parent; unordered_map<string, int> idx;
    auto addst = [&](const Cfg& c, int par) { string k = key(c); if (idx.emplace(k, (int)states.size()).second) { states.push_back(k); parent.push_back(par); } };
    { vector<Cfg> o; normalize(t0, h0, 5, o); for (auto& c : o) addst(c, -1); }
    int round = 0; string result = "CLOSED"; int failat = -1;
    while (true) {
        round++; changed = false; size_t before = states.size();
        vector<Cfg> o;
        for (size_t i = 0; i < states.size(); i++) {
            Cfg c = unkey(states[i]);
            Tr tr = TT[c.q][c.t[c.h]];
            try {
                if (tr.halt) throw FailEx{"halt"};
                c.t[c.h] = tr.w;
                Cfg e = enter(c.t, c.h + tr.d, tr.d, tr.q);
                o.clear(); normalize(e.t, e.h, e.q, o);
            } catch (FailEx& f) { result = f.msg; failat = i; break; }
            for (auto& d : o) { if (d.t.size() > 250) { result = "tape too long"; failat = i; break; } addst(d, (int)i); }
            if (failat >= 0) break;
            if (states.size() > MAXSTATES) { result = "too many states"; break; }
        }
        fprintf(stderr, "round %d states %zu grams %zu zones %zu\n", round, states.size(), S.size(), ZONES.size());
        if (result != "CLOSED") break;
        if (!changed && states.size() == before) break;
    }
    printf("%s states %zu rounds %d grams %zu zones %zu\n", result.c_str(), states.size(), round, S.size(), ZONES.size());
    if (failat >= 0) {
        vector<int> path; for (int i = failat; i >= 0; i = parent[i]) path.push_back(i);
        reverse(path.begin(), path.end());
        for (size_t i = path.size() > (size_t)lines ? path.size() - lines : 0; i < path.size(); i++) printf("%s\n", show(unkey(states[path[i]])).c_str());
    }
    return 0;
}
