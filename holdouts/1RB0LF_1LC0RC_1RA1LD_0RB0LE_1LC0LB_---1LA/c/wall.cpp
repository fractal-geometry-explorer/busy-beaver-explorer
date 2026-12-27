// Exact event engine with full-size lengths for the base-4 wall counter 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA.
// Same steps as event_engine.py (a jump over plain sweeps, then one exact sweep).  The rules of exact sweeps are not in
// here: they are asked from digits.py (symbolic runs of the machine) through a callback and kept.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <string>
#include <sstream>
#include <unordered_map>
#include <vector>
using namespace std;
typedef uint64_t u64; typedef unsigned __int128 u128; typedef int64_t i64;
#define NEED(c, msg) do { if (!(c)) { fprintf(stderr, "%s (line %d)\n", msg, __LINE__); abort(); } } while (0)

struct Big {                                   // a number >= 0, no leading zero words
    vector<u64> a;
    Big(u64 x = 0) { if (x) a.push_back(x); }
    void trim() { while (!a.empty() && !a.back()) a.pop_back(); }
    bool zero() const { return a.empty(); }
    bool fits() const { return a.size() <= 1; }
    u64 low() const { return a.empty() ? 0 : a[0]; }
    size_t bits() const { return a.empty() ? 0 : a.size() * 64 - __builtin_clzll(a.back()); }
    u64 word(size_t i) const { return i < a.size() ? a[i] : 0; }
    u64 shword(size_t i, size_t sh) const {    // word i of this >> sh
        size_t w = sh / 64, b = sh % 64; u64 x = word(i + w) >> b;
        return b ? x | word(i + w + 1) << (64 - b) : x;
    }
    void add(const Big& o, size_t sh = 0) {    // += o >> sh
        size_t nb = o.bits(); if (nb <= sh) return;
        size_t n = (nb - sh + 63) / 64; if (a.size() < n) a.resize(n);
        u64 c = 0;
        for (size_t i = 0; i < n || c; i++) {
            if (i == a.size()) a.push_back(0);
            u128 s = (u128)a[i] + (i < n ? o.shword(i, sh) : 0) + c; a[i] = (u64)s; c = (u64)(s >> 64);
        }
    }
    void sub(const Big& o, size_t sh = 0) {    // -= o >> sh
        size_t nb = o.bits(); if (nb <= sh) return;
        size_t n = (nb - sh + 63) / 64; NEED(n <= a.size(), "negative");
        u64 c = 0;
        for (size_t i = 0; i < n || c; i++) {
            NEED(i < a.size(), "negative");
            u64 y = i < n ? o.shword(i, sh) : 0; u128 d = (u128)a[i] - y - c; a[i] = (u64)d; c = (u64)(d >> 64) & 1;
        }
        trim();
    }
    void addi(i64 x) {
        if (x >= 0) { u64 c = x; for (size_t i = 0; c; i++) { if (i == a.size()) { a.push_back(c); return; } a[i] += c; c = a[i] < c; } }
        else { u64 c = -x; for (size_t i = 0; c; i++) { NEED(i < a.size(), "negative"); u64 y = a[i]; a[i] = y - c; c = y < c; } trim(); }
    }
    void shl(size_t s) {
        if (a.empty()) return;
        size_t w = s / 64, b = s % 64, n = a.size(); vector<u64> r(n + w + 1);
        for (size_t i = 0; i < n; i++) { r[i + w] |= a[i] << b; if (b) r[i + w + 1] |= a[i] >> (64 - b); }
        a.swap(r); trim();
    }
    Big mul(const Big& o) const {
        Big r; r.a.assign(a.size() + o.a.size() + 1, 0);
        for (size_t i = 0; i < a.size(); i++) {
            u64 c = 0;
            for (size_t j = 0; j < o.a.size() || c; j++) {
                u128 s = (u128)a[i] * o.word(j) + r.a[i + j] + c; r.a[i + j] = (u64)s; c = (u64)(s >> 64);
            }
        }
        r.trim(); return r;
    }
    double lg() const {                        // log2
        if (a.empty()) return -1e18;
        size_t b = bits(); u64 top = b >= 64 ? shword(0, b - 64) : a[0] << (64 - b);
        return (double)b + log2((double)top) - 64;
    }
};
int cmp(const Big& x, const Big& y) {
    if (x.a.size() != y.a.size()) return x.a.size() < y.a.size() ? -1 : 1;
    for (size_t i = x.a.size(); i--;) if (x.a[i] != y.a[i]) return x.a[i] < y.a[i] ? -1 : 1;
    return 0;
}
Big divide(Big x, const Big& y) {              // floor
    Big q; if (cmp(x, y) < 0) return q;
    size_t s = x.bits() - y.bits(); q.a.assign(s / 64 + 1, 0);
    Big z = y; z.shl(s);
    for (size_t i = s + 1; i--;) {
        if (cmp(x, z) >= 0) { x.sub(z); q.a[i / 64] |= 1ull << (i % 64); }
        Big t; t.add(z, 1); z = t;
    }
    q.trim(); return q;
}

enum { W0, W1, W2, W3, U, S_, T_ };
struct Digit { int w; Big r; };
typedef vector<Digit> Tape;
struct Term { int v; i64 a; };
struct Lin { i64 k; vector<Term> t; };
struct Rule { char res; vector<pair<int, Lin>> d; Lin last; int end; };
typedef const char* (*Ask)(const char*);

struct Block { bool run; Big k; int a, b; };
static const vector<vector<pair<int, int>>> SHAPE = {{{4, 1}}, {{2, 2}}, {{2, 2}, {2, 1}, {4, 1}}, {{2, 2}, {2, 2}},
                                                    {{2, 3}}, {{1, 1}}, {{3, 1}}};
static const int ORDER[] = {W2, W3, S_, W0, W1, T_, U};

static const int OWN[4] = {-1, -2, 0, 3};
static int TAB[17][4][5];                      // first arrival with run < 4: [run][phase][phase of the left neighbour, 4 = none]
int first_low(int run, int p, int py) {
    int t = 1, q = p, qy = py;
    for (int z = 0; z < 400; z++) {
        if (run < 4) return t;
        int ph = q % 4; run += OWN[ph];
        if (ph == 3) { if (py == 4) return t + 1; if (qy % 2 == 1) run -= 2; qy++; }
        q++; t++;
    }
    NEED(0, "first_low");
}

struct Engine {
    Tape D; Big L; int end; Ask ask; unordered_map<string, Rule> memo; u64 events = 0, skips = 0;

    const Rule& rule(const string& key) {
        auto it = memo.find(key); if (it != memo.end()) return it->second;
        Rule r; istringstream in(ask(key.c_str())); string s; in >> s; r.res = s[0];
        auto lin = [&]() { Lin l; int n; in >> l.k >> n; for (int i = 0; i < n; i++) { Term t; in >> t.v >> t.a; l.t.push_back(t); } return l; };
        if (r.res == 'o') { int m; in >> m >> r.end; for (int i = 0; i < m; i++) { int w; in >> w; Lin l = lin(); r.d.push_back({w, l}); } r.last = lin(); }
        return memo.emplace(key, r).first->second;
    }
    static void put(string& key, const Big& k) { key += k.fits() && k.low() <= 7 ? to_string(k.low()) : string("b") + char('6' + (k.low() & 1)); key += ' '; }
    static Tape canon(const Tape& D) {
        vector<Block> b;
        auto run = [&](const Big& k) { if (!b.empty() && b.back().run) b.back().k.add(k); else b.push_back({true, k, 0, 0}); };
        for (auto& d : D) { if (!d.r.zero()) run(d.r); for (auto& x : SHAPE[d.w]) if (x.first == 2 && x.second == 1) run(Big(1)); else b.push_back({false, Big(), x.first, x.second}); }
        Tape o; Big k; size_t i = 0;
        while (i < b.size()) {
            if (b[i].run) { k.add(b[i].k); i++; continue; }
            int f = -1;
            for (int w : ORDER) {
                auto& s = SHAPE[w]; if (i + s.size() > b.size()) continue; bool ok = true;
                for (size_t q = 0; q < s.size() && ok; q++) { auto& x = b[i + q]; ok = s[q] == make_pair(2, 1) ? x.run && x.k.fits() && x.k.low() == 1 : !x.run && x.a == s[q].first && x.b == s[q].second; }
                if (ok) { f = w; break; }
            }
            NEED(f >= 0, "unknown wall"); o.push_back({f, k}); k = Big(); i += SHAPE[f].size();
        }
        NEED(k.zero(), "run left over"); return o;
    }
    static Big value(const Lin& l, const vector<const Big*>& win, const Big& last) {
        Big p, m; if (l.k >= 0) p.addi(l.k); else m.addi(-l.k);
        for (auto& t : l.t) {
            const Big& r = t.v < 0 ? last : *win[t.v]; Big x = r; x.addi(-(i64)(6 + (r.low() & 1)));
            Big h; h.add(x, 1); h = h.mul(Big((u64)llabs(t.a))); if (t.a > 0) p.add(h); else m.add(h);
        }
        p.sub(m); return p;
    }
    // one sweep; the digits in front of `from` stay and are not returned
    void sweep(const Tape& X, const Big& last, int en, Tape& out, size_t& from, Big& nl, int& ne) {
        size_t n = X.size(), j = 0; while (j < n && X[n - 1 - j].w == W3) j++;
        for (size_t w = min(n, j + 1);; w++) {
            string key = w == n ? "1 " : "0 "; vector<const Big*> win;
            for (size_t i = n - w; i < n; i++) { key += char('0' + X[i].w); key += ':'; put(key, X[i].r); win.push_back(&X[i].r); }
            key += "| "; put(key, last); key += char('0' + en);
            const Rule& r = rule(key);
            if (r.res == 't' && w < n) continue;
            NEED(r.res == 'o', ("STOP " + string(1, r.res) + " at " + key).c_str());
            from = n - w > 3 ? n - w - 3 : 0; Tape y(X.begin() + from, X.begin() + (n - w));
            for (auto& d : r.d) y.push_back({d.first, value(d.second, win, last)});
            out = canon(y); nl = value(r.last, win, last); ne = r.end; return;
        }
    }
    static bool same(const Digit& a, const Digit& b) { return a.w == b.w && cmp(a.r, b.r) == 0; }
    void exact(size_t margin = 6) {
        size_t n = D.size(), j = 0; while (j < n && D[n - 1 - j].w == W3) j++;
        size_t c0 = n - j; vector<char> keep(n, 0);
        for (size_t i = 0; i < c0; i++) keep[i] = 1;
        for (size_t i = c0; i < min(n, c0 + 3); i++) keep[i] = 1;
        for (size_t i = max(c0, n - 2); i < n; i++) keep[i] = 1;
        for (size_t i = c0; i < n; i++) if (D[i].r.fits() && D[i].r.low() < 12) for (size_t t = max(c0, i < 2 ? 0 : i - 2); t < min(n, i + 3); t++) keep[t] = 1;
        size_t i0 = c0; while (i0 < n && keep[i0]) i0++;
        Tape o; size_t from; Big nl; int ne;
        if (i0 == n) { sweep(D, L, end, o, from, nl, ne); D.resize(from); for (auto& d : o) D.push_back(move(d)); L = nl; end = ne; return; }
        // cut the long carry chain: only the last digits in front of it and the kept ones go into the small tape
        size_t h = c0 > margin ? c0 - margin : 0; Tape X; size_t pos0 = 0; bool parity[2] = {false, false};
        for (size_t i = h; i < n; i++) if (keep[i]) { if (i < i0) pos0++; X.push_back(D[i]); } else parity[D[i].r.low() & 1] = true;
        Tape R0; Big l0; int e0; sweep(X, L, end, R0, from, l0, e0); size_t f0 = from;
        if (h && !f0) return exact(margin * 8);
        int w1 = -1; bool up = false; u64 off = 0; size_t q = 0; const Big* rs[2] = {0, 0};
        for (size_t i = i0; i < n; i++) if (!keep[i] && !rs[D[i].r.low() & 1]) rs[D[i].r.low() & 1] = &D[i].r;
        bool first = true;
        for (int pa = 0; pa < 2; pa++) if (rs[pa]) for (int more = 0; more < 2; more++) {
            Digit z{W3, *rs[pa]}; z.r.addi(2 * more); Tape Y = X; Y.insert(Y.begin() + pos0, z);
            Tape R; Big l; int e; sweep(Y, L, end, R, from, l, e);
            NEED(from == f0 && cmp(l, l0) == 0 && e == e0 && R.size() == R0.size() + 1, "cut chain");
            size_t k = 0; while (k < R0.size() && same(R0[k], R[k])) k++;
            for (size_t t = k; t < R0.size(); t++) NEED(same(R0[t], R[t + 1]), "cut chain");
            bool u = cmp(R[k].r, z.r) >= 0; Big d = u ? R[k].r : z.r; d.sub(u ? z.r : R[k].r); NEED(d.fits(), "cut chain");
            if (first) { w1 = R[k].w; up = u; off = d.low(); q = k; first = false; }
            else NEED(w1 == R[k].w && up == u && off == d.low() && q == k, "cut chain");
        }
        Tape tail; tail.reserve(n - i0 + 8); size_t t = q; for (size_t i = i0; i < n; i++)
            if (!keep[i]) { tail.push_back({w1, move(D[i].r)}); tail.back().r.addi(up ? (i64)off : -(i64)off); }
            else tail.push_back(R0[t++]);
        for (; t < R0.size(); t++) tail.push_back(R0[t]);
        // digits h..h+f0-1 are unchanged (the first f0 of X)
        D.resize(h + f0); for (size_t k = 0; k < q; k++) D.push_back(R0[k]);
        for (auto& d : tail) D.push_back(move(d));
        L = l0; end = e0;
    }
    // number of plain sweeps that can be skipped, plus one
    Big next_bad() {
        if (L.fits() && L.low() < 8) return Big(1);
        size_t n = D.size(); Big W; W.a.assign(n / 32 + 2, 0); vector<double> lo; double best = 1e300; size_t j = 0; bool wall = false;
        for (; j < n; j++) {
            const Digit& d = D[n - 1 - j];
            if (d.w > W3) { wall = true; break; }
            double l = d.r.lg() + 2; lo.push_back(l > 6 ? l + 2.0 * j : 0);
            double ub = (l > 6 ? l + 1e-1 : 7) + 2.0 * j; if (ub < best) best = ub;
            W.a[j / 32] |= (u64)d.w << (2 * (j % 32));
        }
        Big low; bool have = false;
        auto vlow = [&](size_t k) { Big v; v.a.assign(W.a.begin(), W.a.begin() + min(W.a.size(), k / 32 + 1)); v.a[k / 32] &= (k % 32) ? (1ull << (2 * (k % 32))) - 1 : 0; v.trim(); return v; };
        for (size_t k = 0; k < j; k++) {
            if (lo[k] > best + 0.2) continue;
            const Digit& d = D[n - 1 - k]; int py = k + 1 < n ? D[n - 2 - k].w : 4; if (py > 3) py = 4;
            Big t;
            if (py < 4 && !(d.r.fits() && d.r.low() < 16)) { Big r = d.r; r.addi(-12); Big c; c.add(r, 2); int rest = 12 + (r.low() & 3); c.shl(4); c.addi(TAB[rest][d.w][py]); t = c; }
            else t = Big(TAB[d.r.fits() && d.r.low() < 16 ? d.r.low() : 16][d.w][py]);
            t.shl(2 * k); t.sub(vlow(k));
            if (!have || cmp(t, low) < 0) { low = t; have = true; }
        }
        if (wall || j == n) { Big t(1); t.shl(2 * j); Big w = W; w.trim(); t.sub(w); if (!have || cmp(t, low) < 0) low = t; }
        return low;
    }
    void plain(const Big& N) {
        size_t n = D.size(), m = min(n, N.bits() / 2 + 2); while (m < n && D[n - m].w == W3) m++;  // a carry runs through all W3
        Big W; W.a.assign(m / 32 + 1, 0);
        for (size_t j = 0; j < m; j++) if (D[n - 1 - j].w <= W3) W.a[j / 32] |= (u64)D[n - 1 - j].w << (2 * (j % 32));
        W.trim(); Big Z = W; Z.add(N);
        auto low2 = [&](size_t j) { return (int)((Z.shword(0, 2 * j) - W.shword(0, 2 * j)) & 3); };  // A_j mod 4
        auto none = [&](size_t j) {            // A_j == 0
            size_t w = 2 * j / 64; for (size_t i = max(Z.a.size(), W.a.size()); i-- > w + 1;) if (Z.word(i) != W.word(i)) return false;
            return Z.word(w) >> (2 * j % 64) == W.word(w) >> (2 * j % 64); };
        size_t J = m; while (J > 0 && none(J - 1)) J--;
        for (size_t j = 0; j < J; j++) {
            Digit& d = D[n - 1 - j]; NEED(d.w <= W3, "plain sweep at a wall"); int p = d.w, s = low2(j), small = 0;
            for (int q = 0; q < s; q++) small += OWN[(p + q) & 3];
            if (j + 1 < J) {
                int pl = D[n - 2 - j].w, sl = low2(j + 1), ex = 0; for (int q = 0; q < sl; q++) ex += (pl + q) & 1;
                int carry = (Z.shword(0, 2 * (j + 1)) ^ W.shword(0, 2 * (j + 1)) ^ N.shword(0, 2 * (j + 1))) & 1;
                small += sl - 2 * ex - carry;      // A = (N >> 2(j+1)) + carry
                if (small >= 0) { d.r.addi(small); d.r.sub(N, 2 * (j + 1)); } else { d.r.sub(N, 2 * (j + 1)); d.r.addi(small); }
            } else d.r.addi(small);
            if (j == 0) { int ex = 0; for (int q = 0; q < s; q++) ex += (p + q) & 1; L.add(N); L.addi(s); L.addi(-2 * ex); }
        }
        for (size_t j = 0; j < J; j++) D[n - 1 - j].w = Z.shword(0, 2 * j) & 3;
    }
    void step() { Big N = next_bad(); N.addi(-1); if (!N.zero()) plain(N); exact(); events++; }

    // a local cycle that moves every run by a constant: many rounds at once
    vector<u64> hist;
    u64 sig() const {
        u64 h = end; auto mix = [&](u64 x) { h = (h ^ x) * 0x9E3779B97F4A7C15ull; h ^= h >> 29; };
        for (auto& d : D) { mix(d.w); mix(d.r.fits() && d.r.low() < 64 ? d.r.low() : 100 + (d.r.low() & 1)); }
        mix(L.fits() && L.low() < 64 ? L.low() : 100 + (L.low() & 1)); return h;
    }
    size_t count_u() const { size_t c = 0; for (auto& d : D) c += d.w == U; return c; }
    void snap(vector<Big>& v) { v.clear(); for (auto& d : D) v.push_back(d.r); v.push_back(L); }
    bool skip() {
        size_t i = hist.size() - 1, P = 0;
        for (size_t p = 1; 3 * p <= i && p <= 200; p++) if (hist[i] == hist[i - p]) { P = hist[i - p] == hist[i - 2 * p] && hist[i - 2 * p] == hist[i - 3 * p] ? p : 0; break; }
        if (!P) return false;
        vector<Big> v[4]; snap(v[0]); u64 h = hist[i];
        for (int k = 1; k < 4; k++) { for (size_t q = 0; q < P; q++) { step(); hist.push_back(sig()); } if (hist.back() != h) return false; snap(v[k]); if (v[k].size() != v[0].size()) return false; }
        size_t m = v[0].size(); vector<Big> d(m); vector<char> neg(m); double best = 1e300; vector<double> est(m, 1e300);
        for (size_t x = 0; x < m; x++) for (int k = 0; k < 3; k++) {
            bool g = cmp(v[k + 1][x], v[k][x]) < 0; Big e = g ? v[k][x] : v[k + 1][x]; e.sub(g ? v[k + 1][x] : v[k][x]);
            if (k == 0) { d[x] = e; neg[x] = g; } else if (neg[x] != g || cmp(e, d[x])) return false;
        }
        for (size_t x = 0; x < m; x++) if (neg[x]) { est[x] = v[3][x].lg() - d[x].lg(); if (est[x] < best) best = est[x]; }
        NEED(best < 1e299, "a cycle without end"); Big K; bool have = false;
        for (size_t x = 0; x < m; x++) if (neg[x] && est[x] < max(best + 0.1, 12.0)) {
            Big y = v[3][x], z = d[x]; z.shl(2); z.addi(64); if (cmp(y, z) <= 0) return false;
            y.sub(z); y = divide(y, d[x]); if (!have || cmp(y, K) < 0) { K = y; have = true; }
        }
        if (K.fits() && K.low() < 2) return false;
        for (size_t x = 0; x < m; x++) if (!d[x].zero()) { Big y = K.mul(d[x]); Big& r = x + 1 < m ? D[x].r : L; if (neg[x]) r.sub(y); else r.add(y); }
        skips++; return true;
    }
    bool home(u64 stop) const {
        size_t n = D.size(); if (!(L.fits() && L.low() == 1 && end == 1 && D[n - 1].w == W1)) return false;
        for (size_t i = 1; i + 1 < n; i++) if (D[i].w != U) return false;
        Big h(4608); h.shl(2 * (n - 2)); h.addi(4824757); if (cmp(h, D[n - 1].r)) return false;
        for (size_t i = 2; i < n; i++) { Big s(stop); s.shl(2 * (i - 1)); if (cmp(D[i].r, s) <= 0) return false; }
        return true;
    }
    int merge(u64 stop, int limit) {
        size_t quiet = 0; int c = 0; hist.clear();
        while (c < limit) {
            size_t old = count_u(); step(); quiet++;
            if (count_u() > old + 1) { c++; quiet = 0; hist.clear(); if (home(stop)) return c; }
            else if (quiet > 2 * D.size() + 400) { hist.push_back(sig()); if (hist.size() > 8 && skip()) hist.clear(); }
        }
        return -1;
    }
};

extern "C" {
void* wc_new(Ask ask) { for (int r = 0; r < 17; r++) for (int p = 0; p < 4; p++) for (int y = 0; y < 5; y++) if (r < 16 || y == 4) TAB[r][p][y] = first_low(r == 16 ? 100000 : r, p, y); Engine* e = new Engine; e->ask = ask; return e; }
static Big from(const unsigned char* b, size_t n) { Big r; r.a.assign(n / 8 + 1, 0); memcpy(r.a.data(), b, n); r.trim(); return r; }
void wc_clear(void* h, int end, const unsigned char* L, size_t n) { Engine* e = (Engine*)h; e->D.clear(); e->end = end; e->L = from(L, n); }
void wc_push(void* h, int w, const unsigned char* b, size_t n) { ((Engine*)h)->D.push_back({w, from(b, n)}); }
int wc_merge(void* h, u64 stop, int limit) { try { return ((Engine*)h)->merge(stop, limit); } catch (int) { return -2; } }
int wc_step(void* h) { try { ((Engine*)h)->step(); return 0; } catch (int) { return -2; } }
size_t wc_size(void* h) { return ((Engine*)h)->D.size(); }
u64 wc_info(void* h, int k) { Engine* e = (Engine*)h; return k == 0 ? e->events : k == 1 ? e->skips : k == 2 ? e->memo.size() : e->end; }
size_t wc_bytes(void* h, size_t i) { Engine* e = (Engine*)h; return (i < e->D.size() ? e->D[i].r : e->L).a.size() * 8; }
int wc_get(void* h, size_t i, unsigned char* b) { Engine* e = (Engine*)h; const Big& r = i < e->D.size() ? e->D[i].r : e->L; memcpy(b, r.a.data(), r.a.size() * 8); return i < e->D.size() ? e->D[i].w : -1; }
}
