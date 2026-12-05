// recsigc: the record-alternation signature of the equivalence screen (tools/c/recseq.c), from an accelerated run.
// A copy of rleaccel.cpp with two changes, as tools/py/eqvscreen/recsig.py: the blank tape beyond the visited part is
// its own symbol (64, read as a 0 block), and the outermost visited block on a side, while the head has not yet
// reached all K of its cells, is tagged (128 + block).  No rule proof may read either (the proof fails), so every new
// record cell is made by a plain macro step, where the depth reached into the block is computed cell by cell, and the
// record extents are exact at every K.  With the back block (Kb) the K cells left of the origin are carried from the
// start, so records among them, before the first left pull, are not seen; drop events with an extent <= 2K + 1.
// Agrees with recsig.py and with recseq.c on 24 holdouts (all events past the first block window).
//
// usage: recsigc MACHINE K MAX_MACRO --seconds S --maxev N    prints: MACHINE side:lo:hi:S ... | log10steps=.. nev=.. K=..
//
// ---- the rleaccel.cpp header follows ----
// C++ port of tools/py/bbtools/rleaccel.py (same algorithm, same policy, so macro-step counts agree with the
// Python program run for run): run-length tape of K-cell blocks, chain steps, and cycle jumps used only after the
// one-cycle rule has been proved by a symbolic replay.  Run lengths are 128-bit and the step count is 256-bit (the
// program stops with OVERFLOW when a run length passes 2^100 or the step count passes 2^250, about 1.8e75; a cycle
// jump that would pass them is not made, so the reported macro count, step count and tape are exact).  Machines whose
// counts grow exponentially pass these limits after a few hundred jumps; rleaccel_rec.py has no limit.
//
// K with a trailing b (e.g. 2b) runs on the back-symbol macro machine of rleaccel.BackMacro (after Ligocki's
// Quick_Sim): the head carries the block just behind it, so the macro state is q << K | back, and a transition runs
// the base machine on the 2K cells (back block, block ahead) until the head leaves them.  Run for run the same as
// rleaccel.Sim(m, K, back=True).  K with bW (e.g. 6b2, W = 2..4) carries the W blocks behind the head (the back
// window of rleaccel.BackMacro(m, K, W)): the state is q << WK | backs, a transition runs the (W+1)K cells, and a turn
// that reaches up to W blocks back is one macro step.  Run for run the same as rleaccel.Sim(m, K, back=W).
//
// K = auto first runs K = 1..6 with and without the back symbol (auto2: also with the two-block window), PROBE
// seconds each (default 2), round robin in
// slices of 200,000 macro steps, and continues the run that got furthest (a run that ended comes first), as
// rleaccel_rec.probe does.  The chosen setting is printed ("K 4b"); give it explicitly to repeat a run exactly.
//
// usage: rleaccel MACHINE K MAX_MACRO [checkpoint-file [seconds-between-checkpoints]] [options]
//        rleaccel MACHINE auto|auto2 MAX_MACRO [--probe PROBE] [options]
//   options: --seconds S   stop after S seconds (probe included) at the end of a slice of 5,000,000 macro steps; the
//                          macro count printed then repeats the run exactly with the K printed
//            --tape        also print the final tape (for tools/tests/test_rleaccel_cpp.py)
//   prints lines "macro N steps S cells W"; with a checkpoint file the tape is saved there and a later call resumes
//   (rules are learned again after a resume, so macro counts then differ from an uninterrupted run; steps are exact).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <ctime>
#include <chrono>
#include <string>
#include <vector>
#include <memory>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
using namespace std;
typedef int64_t i64;
typedef __int128 i128;
typedef unsigned __int128 u128;
static const i64 INF = -1;
static const i128 CMAX = (i128)1 << 100;   // largest run length

// 256-bit two's complement integer, enough for the step count and for exact cycle-jump arithmetic
struct U256 {
    uint64_t w[4];
    U256() { w[0] = w[1] = w[2] = w[3] = 0; }
    static U256 of(i128 x) { U256 r; r.w[0] = (uint64_t)x; r.w[1] = (uint64_t)((u128)x >> 64); r.w[2] = r.w[3] = x < 0 ? ~0ULL : 0; return r; }
    static U256 ofu(u128 x) { U256 r; r.w[0] = (uint64_t)x; r.w[1] = (uint64_t)(x >> 64); return r; }
    static U256 pow2(int k) { U256 r; r.w[k / 64] = 1ULL << (k % 64); return r; }
    bool neg() const { return w[3] >> 63; }
    bool zero() const { return !(w[0] | w[1] | w[2] | w[3]); }
    U256 &operator+=(const U256 &o) {
        u128 c = 0;
        for (int i = 0; i < 4; i++) { c += (u128)w[i] + o.w[i]; w[i] = (uint64_t)c; c >>= 64; }
        return *this;
    }
    U256 &operator+=(u128 x) {   // the hot path: add a nonnegative 128-bit number
        u128 lo = (u128)w[0] | ((u128)w[1] << 64), s = lo + x;
        w[0] = (uint64_t)s; w[1] = (uint64_t)(s >> 64);
        if (s < lo && ++w[2] == 0) ++w[3];
        return *this;
    }
    U256 operator+(const U256 &o) const { U256 r = *this; r += o; return r; }
    U256 operator*(const U256 &o) const {   // modulo 2^256 (exact when the true product fits)
        U256 r;
        for (int i = 0; i < 4; i++) {
            u128 c = 0;
            for (int j = 0; i + j < 4; j++) { c += (u128)w[i] * o.w[j] + r.w[i + j]; r.w[i + j] = (uint64_t)c; c >>= 64; }
        }
        return r;
    }
    U256 half() const { U256 r; for (int i = 0; i < 4; i++) r.w[i] = (w[i] >> 1) | (i < 3 ? w[i + 1] << 63 : w[3] & (1ULL << 63)); return r; }
    bool operator<(const U256 &o) const { for (int i = 3; i >= 0; i--) if (w[i] != o.w[i]) return w[i] < o.w[i]; return false; }   // unsigned
    bool operator>(const U256 &o) const { return o < *this; }
    double dbl() const { double r = 0; for (int i = 3; i >= 0; i--) r = r * 18446744073709551616.0 + (double)w[i]; return r; }
};
static const U256 SMAX = U256::pow2(250);
static string dec(u128 x) { if (x == 0) return "0"; string s; while (x) { s = char('0' + (int)(x % 10)) + s; x /= 10; } return s; }   // largest step count
// bits of |x|
static int bits(i128 x) { u128 a = x < 0 ? -(u128)x : (u128)x; int n = 0; while (a) { n++; a >>= 1; } return n; }

struct Tr { int kind; int ns, nq, nd; i64 st; };   // kind 0 ok, 1 halt, 2 loop
static int T[8][2][3]; static bool Thalt[8][2];
static int NST;

static bool parse(const char *m) {
    int q = 0; const char *p = m;
    while (*p) {
        if (q >= 8) return false;
        for (int b = 0; b < 2; b++) {
            if (strlen(p) < 3) return false;
            if (p[0] == '-') Thalt[q][b] = true;
            else { Thalt[q][b] = false; T[q][b][0] = p[0] - '0'; T[q][b][1] = p[1] == 'R' ? 1 : -1; T[q][b][2] = p[2] - 'A'; }
            p += 3;
        }
        q++; if (*p == '_') p++;
    }
    NST = q;
    return q > 0;
}

struct Run { int sym; i128 cnt; };
struct Key {
    uint64_t a, b, c;
    bool operator==(const Key &o) const { return a == o.a && b == o.b && c == o.c; }
};
struct KeyHash { size_t operator()(const Key &k) const { uint64_t h = k.a * 0x9E3779B97F4A7C15ULL; h ^= (k.b + 0x7F4A7C15ULL) * 0xC2B2AE3D27D4EB4FULL; h ^= (k.c + 13) * 0x165667B19E3779F9ULL; return h ^ (h >> 29); } };

static const int W = 8;
static const int VS = 64, TG = 128;   // virgin blank; tagged partial outermost block (TG + block)
static string dec(u128 x);
struct Lin { i128 c; vector<pair<int, i64>> a; };
static Lin lin_add(const Lin &x, const Lin &y, i64 mul) {
    Lin r; r.c = x.c + y.c * mul; r.a = x.a;
    for (auto &p : y.a) {
        bool f = false;
        for (size_t i = 0; i < r.a.size(); i++) if (r.a[i].first == p.first) {
            r.a[i].second += p.second * mul; f = true;
            if (r.a[i].second == 0) r.a.erase(r.a.begin() + i);
            break;
        }
        if (!f && p.second * mul != 0) r.a.push_back(make_pair(p.first, p.second * mul));
    }
    return r;
}
struct SRun { int sym; bool islin; i128 cnt; Lin lin; };
struct Rule {
    vector<int> spec[2]; vector<i128> consts[2]; vector<i128> mins, deltas; i128 sc; vector<i128> sa; vector<pair<int, int>> home;
};
struct Past { int q, d; vector<Run> L, R; uint64_t nmacro; uint64_t prevdelta; };
struct ProofFail {};
static void spush(vector<SRun> &st, int ns, const SRun &c) {
    if (!st.empty() && st.back().sym == ns) {
        SRun &o = st.back();
        if (!o.islin && o.cnt == INF) return;
        if (!o.islin && !c.islin) o.cnt += c.cnt;
        else if (!o.islin) { Lin t; t.c = o.cnt; o.lin = lin_add(c.lin, t, 1); o.islin = true; }
        else if (!c.islin) o.lin.c += c.cnt;
        else o.lin = lin_add(o.lin, c.lin, 1);
    } else { SRun n = c; n.sym = ns; st.push_back(n); }
}

static const uint64_t maxloop = 4000; static const i64 gen_thresh = 4;

struct Sim {
    int K, bw; bool back;   // bw = number of blocks carried behind the head (0: plain blocks)
    // macro transitions, memoised: index (combined state, block, direction); combined state = q, or q << K | back
    vector<Tr> memo; vector<char> have; unordered_map<uint64_t, Tr> bigmemo;   // bigmemo when the state space is large
    vector<Run> L, R; int q = 0, d = 1;
    U256 steps; uint64_t nmacro = 0;
    i128 blocks[2] = {0, 0}, reach[2] = {0, 0}; int last = -1; vector<string> ev; size_t maxev = 1000;
    unordered_map<uint64_t, int> dmemo;
    i128 extent(int side) const { i128 n = blocks[side] * K - (K - reach[side]); return side == 0 ? n : n - 1; }
    int depth(int qc, int sym, int dd) {
        uint64_t key = ((uint64_t)qc * 64 + sym) * 2 + (dd == 1);
        auto it = dmemo.find(key); if (it != dmemo.end()) return it->second;
        int n = (bw + 1) * K, cells[64], pos, qq = qc >> (bw * K), blocks_[8], a0;
        if (dd == 1) { for (int i = 0; i < bw; i++) blocks_[i] = (qc >> ((bw - 1 - i) * K)) & ((1 << K) - 1); blocks_[bw] = sym; pos = bw * K; a0 = bw * K; }
        else { blocks_[0] = sym; for (int i = 0; i < bw; i++) blocks_[1 + i] = (qc >> (i * K)) & ((1 << K) - 1); pos = K - 1; a0 = 0; }
        for (int j = 0; j <= bw; j++) for (int i = 0; i < K; i++) cells[j * K + i] = (blocks_[j] >> (K - 1 - i)) & 1;
        int best = 0;
        for (int t = 0; t < 1000000; t++) {
            if (pos >= a0 && pos < a0 + K) { int dp = dd == 1 ? pos - a0 + 1 : a0 + K - pos; if (dp > best) best = dp; }
            int c = cells[pos]; if (Thalt[qq][c]) break;
            cells[pos] = T[qq][c][0]; pos += T[qq][c][1]; qq = T[qq][c][2];
            if (pos < 0 || pos >= n) break;
        }
        return dmemo[key] = best;
    }
    void newrec(int side, i128 ne, int q0) {
        i128 old = extent(side);
        if (ne <= old) return;
        bool origin = side == 1 && old < 0;
        if (side != last && !origin) {
            i128 lo = side == 0 ? old + 1 : extent(0), hi = side == 1 ? old + 1 : extent(1);
            if (lo + hi > 0) ev.push_back(to_string(side) + ":" + dec((u128)lo) + ":" + dec((u128)hi) + ":" + string(1, (char)('A' + q0)));
        }
        if (!origin) last = side;
    }
    void edge() {
        vector<Run> &stack = d == 1 ? R : L, &other = d == 1 ? L : R;
        int X = stack.back().sym, side = d == 1 ? 1 : 0, real = X == VS ? 0 : X - TG;
        Tr tr = trans(q, real, d);
        int q0 = q >> (bw * K);
        if (tr.kind != 0) { if (tr.kind == 1) { steps += (u128)tr.st; halted = 1; } else nonhalt = "in-block loop"; return; }
        int dp = depth(q, real, d);
        i128 b, r;
        if (X == VS) { b = blocks[side] + 1; r = dp; } else { b = blocks[side]; r = reach[side] > dp ? reach[side] : dp; }
        newrec(side, b * K - (K - r) - (side == 1 ? 1 : 0), q0);
        blocks[side] = b; reach[side] = r;
        if (X == VS && tr.nq == q && tr.nd == d) { nonhalt = "runs off to infinity"; return; }
        if (X != VS) stack.pop_back();
        int sym; vector<Run> *tgt;
        if (tr.nd == d) { tgt = &other; sym = tr.ns; } else { tgt = &stack; sym = r >= K ? tr.ns : TG + tr.ns; }
        Run &o = tgt->back();
        if (o.sym == sym && o.cnt != INF && sym < VS) o.cnt += 1; else tgt->push_back(Run{sym, 1});
        q = tr.nq; d = tr.nd; steps += (u128)tr.st;
    }
    int halted = 0; const char *nonhalt = 0; bool overflow_ = false;
    unordered_map<Key, Past, KeyHash> past;
    unordered_map<Key, vector<Rule>, KeyHash> rules;
    unordered_map<Key, int, KeyHash> fails;
    uint64_t nrules = 0, njumps = 0, nproofs = 0, proofcost = 0;

    Sim(int k, int w) : K(k), bw(w), back(w > 0) {
        size_t nq = (size_t)NST << (bw * K);
        if (bw * K <= 12) { memo.resize(nq * 64 * 2); have.assign(nq * 64 * 2, 0); }
        L.push_back(Run{VS, INF}); R.push_back(Run{VS, INF}); blocks[0] = w > 0 ? 1 : 0; reach[0] = reach[1] = k;
    }
    string label() const { return to_string(K) + (bw == 0 ? "" : bw == 1 ? "b" : "b" + to_string(bw)); }
    int base_state() const { return q >> (bw * K); }
    // the carried blocks, nearest the head first
    int backblock(int i) const { return (q >> (i * K)) & ((1 << K) - 1); }

    // the head enters a K-block (value sym, cell i = bit K-1-i) moving in direction d.  With bw carried blocks
    // (b_1 nearest the head in the low K bits of qc, then b_2, ...) the cells are b_bw .. b_1, block ahead in the
    // direction of motion, as rleaccel.BackMacro
    Tr &trans(int qc, int sym, int dd) {
        if (sym >= VS) sym = sym == VS ? 0 : sym - TG;
        size_t idx = ((size_t)qc * 64 + sym) * 2 + (dd == 1);
        if (memo.empty()) { auto it = bigmemo.find(idx); if (it != bigmemo.end()) return it->second; }
        else if (have[idx]) return memo[idx];
        Tr r; r.ns = r.nq = r.nd = 0; r.st = 0;
        int n = (bw + 1) * K, cells[64], pos, qq = qc >> (bw * K);
        int blocks[8];   // in tape order
        if (dd == 1) { for (int i = 0; i < bw; i++) blocks[i] = (qc >> ((bw - 1 - i) * K)) & ((1 << K) - 1); blocks[bw] = sym; pos = bw * K; }
        else { blocks[0] = sym; for (int i = 0; i < bw; i++) blocks[1 + i] = (qc >> (i * K)) & ((1 << K) - 1); pos = K - 1; }
        for (int j = 0; j <= bw; j++) for (int i = 0; i < K; i++) cells[j * K + i] = (blocks[j] >> (K - 1 - i)) & 1;
        i64 steps_ = 0;
        unordered_set<uint64_t> seen;
        while (true) {
            uint64_t key = (uint64_t)qq | ((uint64_t)pos << 3);
            for (int i = 0; i < n; i++) key |= (uint64_t)cells[i] << (9 + i);
            if (!seen.insert(key).second) { r.kind = 2; break; }
            int c = cells[pos];
            if (Thalt[qq][c]) { r.kind = 1; r.st = steps_ + 1; break; }
            cells[pos] = T[qq][c][0]; pos += T[qq][c][1]; qq = T[qq][c][2]; steps_++;
            if (pos < 0 || pos >= n) {
                r.kind = 0; r.nd = pos >= n ? 1 : -1; r.st = steps_;
                int out[8] = {0};
                for (int j = 0; j <= bw; j++) { out[j] = 0; for (int i = 0; i < K; i++) out[j] = out[j] * 2 + cells[j * K + i]; }
                // the block farthest from the exit is emitted; the others are carried, nearest the exit first
                int emit = r.nd == 1 ? out[0] : out[bw], nb = 0;
                for (int i = 0; i < bw; i++) nb |= (r.nd == 1 ? out[bw - i] : out[i]) << (i * K);
                r.ns = emit; r.nq = (qq << (bw * K)) | nb;
                break;
            }
        }
        if (memo.empty()) return bigmemo[idx] = r;
        have[idx] = 1; memo[idx] = r; return memo[idx];
    }

    Key sig() const {
        Key k; k.a = 0; k.b = 0;
        size_t nl = L.size() < (size_t)W ? L.size() : W, nr = R.size() < (size_t)W ? R.size() : W;
        for (size_t i = L.size() - nl; i < L.size(); i++) k.a = k.a * 256 + L[i].sym;
        for (size_t i = R.size() - nr; i < R.size(); i++) k.b = k.b * 256 + R[i].sym;
        k.c = (uint64_t)q | ((uint64_t)(d == 1) << 32) | ((uint64_t)nl << 40) | ((uint64_t)nr << 48);
        return k;
    }
    inline void basic() {
        vector<Run> &stack = d == 1 ? R : L, &other = d == 1 ? L : R;
        Run &top = stack.back();
        int sym = top.sym; i128 cnt = top.cnt;
        if (sym >= VS) { edge(); return; }
        Tr &tr = trans(q, sym, d);
        if (tr.kind != 0) {
            if (tr.kind == 1) { steps += (u128)tr.st; halted = 1; } else nonhalt = "in-block loop";
            return;
        }
        if (tr.nq == q && tr.nd == d) {
            if (cnt == INF) { nonhalt = "runs off to infinity"; return; }
            stack.pop_back();
            steps += (u128)cnt * (u128)tr.st;
            Run &o = other.back();
            if (o.sym == tr.ns) { if (o.cnt != INF) { o.cnt += cnt; if (o.cnt > CMAX) overflow_ = true; } }
            else other.push_back(Run{tr.ns, cnt});
            return;
        }
        if (cnt != INF) { if (cnt == 1) stack.pop_back(); else top.cnt = cnt - 1; }
        vector<Run> &tgt = tr.nd == d ? other : stack;
        Run &o = tgt.back();
        if (o.sym == tr.ns) { if (o.cnt != INF) o.cnt += 1; }
        else tgt.push_back(Run{tr.ns, 1});
        q = tr.nq; d = tr.nd; steps += (u128)tr.st;
    }

    Rule try_prove(const Past &old, uint64_t nloops) {
        nproofs++;
        vector<SRun> SL, SR; vector<i128> mins; vector<pair<int, int>> home; int nv = 0;
        size_t nl = L.size() < (size_t)W ? L.size() : W, nr = R.size() < (size_t)W ? R.size() : W;
        for (int side = 0; side < 2; side++) {
            const vector<Run> &src = side == 0 ? old.L : old.R; const vector<Run> &cur = side == 0 ? L : R;
            size_t off = side == 0 ? L.size() - nl : R.size() - nr;
            vector<SRun> &dst = side == 0 ? SL : SR;
            for (size_t i = 0; i < src.size(); i++) {
                i128 c = src[i].cnt; SRun s; s.sym = src[i].sym;
                if (c != INF && (c != cur[off + i].cnt || c >= gen_thresh)) {
                    s.islin = true; s.cnt = 0; s.lin.c = 0; s.lin.a.push_back(make_pair(nv, (i64)1));
                    mins.push_back(1); home.push_back(make_pair(side, (int)i)); nv++;
                } else { s.islin = false; s.cnt = c; }
                dst.push_back(s);
            }
        }
        int pq = old.q, pd = old.d; i128 stc = 0; vector<i128> sta(nv, 0);
        for (uint64_t it = 0; it < nloops; it++) {
            vector<SRun> &stack = pd == 1 ? SR : SL, &other = pd == 1 ? SL : SR;
            if (stack.empty()) throw ProofFail();
            SRun top = stack.back();
            if (top.sym >= VS) throw ProofFail();
            Tr &tr = trans(pq, top.sym, pd);
            if (tr.kind != 0) throw ProofFail();
            if (tr.nq == pq && tr.nd == pd) {
                if (!top.islin && top.cnt == INF) throw ProofFail();
                stack.pop_back();
                if (!top.islin) stc += (i128)top.cnt * tr.st;
                else { stc += (i128)top.lin.c * tr.st; for (auto &p : top.lin.a) sta[p.first] += (i128)p.second * tr.st; }
                spush(other, tr.ns, top);
                continue;
            }
            if (!(!top.islin && top.cnt == INF)) {
                if (!top.islin) { if (top.cnt == 1) stack.pop_back(); else stack.back().cnt = top.cnt - 1; }
                else {
                    // need count >= 2 under the current minimums
                    Lin &e = stack.back().lin; i128 lo = e.c;
                    for (auto &p : e.a) { if (p.second < 0) throw ProofFail(); lo += p.second * mins[p.first]; }
                    if (lo < 2) {
                        if (e.a.size() == 1 && e.a[0].second == 1) mins[e.a[0].first] = 2 - e.c;
                        else throw ProofFail();
                    }
                    e.c -= 1;
                }
            }
            SRun one; one.islin = false; one.cnt = 1; one.sym = tr.ns;
            spush(tr.nd == pd ? other : stack, tr.ns, one);
            pq = tr.nq; pd = tr.nd; stc += tr.st;
        }
        if (pq != old.q || pd != old.d || SL.size() != old.L.size() || SR.size() != old.R.size()) throw ProofFail();
        Rule r; r.deltas.assign(nv, 0); int vi = 0;
        for (int side = 0; side < 2; side++) {
            vector<SRun> &fin = side == 0 ? SL : SR; const vector<Run> &src = side == 0 ? old.L : old.R;
            for (size_t i = 0; i < fin.size(); i++) {
                if (fin[i].sym != src[i].sym) throw ProofFail();
                if (vi < nv && home[vi].first == side && home[vi].second == (int)i) {
                    if (!fin[i].islin || fin[i].lin.a.size() != 1 || fin[i].lin.a[0].first != vi || fin[i].lin.a[0].second != 1) throw ProofFail();
                    r.deltas[vi] = fin[i].lin.c; r.spec[side].push_back(vi); vi++;
                } else {
                    if (fin[i].islin || fin[i].cnt != src[i].cnt) throw ProofFail();
                    r.spec[side].push_back(-1);
                }
                r.consts[side].push_back(src[i].cnt);
            }
        }
        r.mins = mins; r.sc = stc; r.sa = sta; r.home = home;
        return r;
    }
    bool apply_rule(const Rule &r) {
        size_t nl = L.size() < (size_t)W ? L.size() : W, nr = R.size() < (size_t)W ? R.size() : W;
        size_t offs[2] = {L.size() - nl, R.size() - nr};
        i128 xs[2 * W + 2]; int nx = 0;
        for (int side = 0; side < 2; side++) {
            vector<Run> &cur = side == 0 ? L : R; size_t n = side == 0 ? nl : nr;
            if (r.spec[side].size() != n) return false;
            for (size_t i = 0; i < n; i++) {
                i128 c = cur[offs[side] + i].cnt; int v = r.spec[side][i];
                if (v < 0) { if (c != r.consts[side][i]) return false; }
                else { if (c == INF || c < r.mins[v]) return false; xs[nx++] = c; }
            }
        }
        i128 k = -1;
        for (size_t v = 0; v < r.deltas.size(); v++) if (r.deltas[v] < 0) {
            i128 kk = (xs[v] - r.mins[v]) / (-r.deltas[v]) + 1;
            if (k < 0 || kk < k) k = kk;
        }
        if (k < 0) { nonhalt = "cycle rule repeats forever"; return true; }
        // exact, before anything is changed: a jump that would take a run length past 2^100 or the step count past
        // 2^250 is not made, and the run stops with OVERFLOW on the exact state before it.  k <= the largest count
        // <= 2^100; every product below is first bounded by bit lengths so that it fits in 255 bits.
        i128 nvs[2 * W + 2];
        bool bad = bits(k) + bits(r.sc) > 250;
        U256 K = U256::of(k), st = K * U256::of(r.sc), tri = (K * U256::of(k - 1)).half();
        for (size_t v = 0; v < r.deltas.size() && !bad; v++) {
            if (bits(r.deltas[v]) + bits(k) > 120) { bad = true; break; }
            nvs[v] = xs[v] + k * r.deltas[v];
            if (nvs[v] > CMAX) { bad = true; break; }
            // sa * (k x + k (k - 1) / 2 * delta)
            if (bits(r.sa[v]) + bits(r.deltas[v]) + 2 * bits(k) > 245 || bits(r.sa[v]) + bits(k) + bits(xs[v]) > 245) { bad = true; break; }
            st += U256::of(r.sa[v]) * (K * U256::of(xs[v]) + tri * U256::of(r.deltas[v]));
        }
        if (bad || st.neg() || steps + st > SMAX) { overflow_ = true; return true; }
        for (size_t v = 0; v < r.deltas.size(); v++) {
            int side = r.home[v].first, i = r.home[v].second;
            (side == 0 ? L : R)[offs[side] + i].cnt = nvs[v];
        }
        steps += st; njumps++;
        return true;
    }
    bool live() const { return !halted && !nonhalt && !overflow_; }
    void run(uint64_t max_macro) {
        while (nmacro < max_macro && live()) {
            nmacro++;
            Key s = sig();
            auto ri = rules.find(s);
            bool done = false;
            if (ri != rules.end()) for (auto &r : ri->second) if (apply_rule(r)) { done = true; break; }
            if (overflow_) { nmacro--; break; }
            if (done) { past.clear(); continue; }
            auto pi = past.find(s);
            bool hadold = pi != past.end(); uint64_t oldn = hadold ? pi->second.nmacro : 0;
            if (hadold) {
                uint64_t nl = nmacro - pi->second.nmacro;
                auto fi = fails.find(s);
                if (nl == pi->second.prevdelta && nl <= maxloop && (fi == fails.end() || fi->second < 3) && proofcost <= 2 * nmacro + 100000) {
                    proofcost += nl;
                    try {
                        Rule r = try_prove(pi->second, nl);
                        vector<Rule> &v = rules[s]; v.push_back(r); nrules++;
                        if (apply_rule(v.back())) {
                            if (overflow_) { nmacro--; break; }
                            past.clear(); continue;
                        }
                    } catch (ProofFail &) { fails[s]++; }
                }
            }
            Past p; p.q = q; p.d = d;
            size_t nl = L.size() < (size_t)W ? L.size() : W, nr = R.size() < (size_t)W ? R.size() : W;
            p.L.assign(L.end() - nl, L.end()); p.R.assign(R.end() - nr, R.end());
            p.nmacro = nmacro; p.prevdelta = hadold ? nmacro - oldn : 0;
            past[s] = p;
            if (past.size() > 20000) past.clear();
            if (rules.size() > 200000) { rules.clear(); fails.clear(); }
            basic();
            if (steps > SMAX) overflow_ = true;
        }
    }
    // tape width in cells; with the back symbol the carried block is put back on the tape behind the head, as
    // rleaccel.Sim.stacks does (it merges into the run next to it, and adds nothing to the blank background)
    u128 width() const {
        u128 w = 0;
        for (size_t i = 1; i < L.size(); i++) w += L[i].cnt;
        for (size_t i = 1; i < R.size(); i++) w += R[i].cnt;
        if (back) {
            const vector<Run> &side = d == 1 ? L : R;
            int top = side.back().sym; bool inf = side.back().cnt == INF;
            for (int i = bw - 1; i >= 0; i--) {   // farthest first, as rleaccel.Sim.stacks
                int b = backblock(i);
                if (top != b || !inf) w += 1;
                if (top != b) { top = b; inf = false; }
            }
        }
        return w * K;
    }
    // the tape with the carried block put back: "tape Q D | L runs, outermost first | R runs, outermost first", runs
    // as block:count (the blank background runs, count -1, left out); the head is on the first cell of the R top block
    // (D = 1) or the last cell of the L top block (D = -1), as in rleaccel.Sim.stacks
    string tape() const {
        vector<Run> l = L, r = R;
        if (back) {
            vector<Run> &side = d == 1 ? l : r;
            for (int i = bw - 1; i >= 0; i--) {
                int b = backblock(i);
                if (side.back().sym != b) side.push_back(Run{b, 1});
                else if (side.back().cnt != INF) side.back().cnt++;
            }
        }
        string o = "tape " + to_string(base_state()) + " " + to_string(d) + " |";
        for (size_t i = 1; i < l.size(); i++) o += " " + to_string(l[i].sym) + ":" + dec((u128)l[i].cnt);
        o += " |";
        for (size_t i = 1; i < r.size(); i++) o += " " + to_string(r[i].sym) + ":" + dec((u128)r[i].cnt);
        return o;
    }
    void save(const char *fn) const {
        string tmp = string(fn) + ".tmp"; FILE *f = fopen(tmp.c_str(), "wb"); if (!f) return;
        uint64_t nL = L.size(), nR = R.size(); int32_t qq = q, dd = d, kk = K | (bw << 8);
        fwrite("RLE3", 4, 1, f); fwrite(&kk, 4, 1, f);
        fwrite(&nmacro, 8, 1, f); fwrite(steps.w, 8, 4, f); fwrite(&qq, 4, 1, f); fwrite(&dd, 4, 1, f); fwrite(&nL, 8, 1, f); fwrite(&nR, 8, 1, f);
        for (int side = 0; side < 2; side++) for (const Run &r : side == 0 ? L : R) {
            int32_t sym = r.sym; fwrite(&sym, 4, 1, f); fwrite(&r.cnt, 16, 1, f);
        }
        fclose(f); rename(tmp.c_str(), fn);
    }
    // 1 loaded, 0 no file, -1 the file is for another block size or back-symbol setting
    int load(const char *fn) {
        FILE *f = fopen(fn, "rb"); if (!f) return 0;
        uint64_t nL, nR; int32_t qq, dd; char mg[4];
        if (fread(mg, 4, 1, f) != 1) { fclose(f); return 0; }
        // RLE3: 256-bit steps and 128-bit counts; RLE2 and the headerless first format: 128-bit steps, 64-bit counts
        bool v3 = memcmp(mg, "RLE3", 4) == 0;
        if (v3 || memcmp(mg, "RLE2", 4) == 0) {
            int32_t kk;
            if (fread(&kk, 4, 1, f) != 1 || kk != (K | (bw << 8))) { fclose(f); return -1; }
        } else {
            // the first format (no header): plain blocks only
            if (back) { fclose(f); return -1; }
            fseek(f, 0, SEEK_SET);
        }
        if (fread(&nmacro, 8, 1, f) != 1) { fclose(f); return 0; }
        steps = U256();
        if (fread(steps.w, 8, v3 ? 4 : 2, f) != (v3 ? 4u : 2u) || fread(&qq, 4, 1, f) != 1 || fread(&dd, 4, 1, f) != 1 || fread(&nL, 8, 1, f) != 1 || fread(&nR, 8, 1, f) != 1) { fclose(f); return 0; }
        L.resize(nL); R.resize(nR);
        for (int side = 0; side < 2; side++) for (Run &r : side == 0 ? L : R) {
            int32_t sym; i64 c64;
            if (v3) { if (fread(&sym, 4, 1, f) != 1 || fread(&r.cnt, 16, 1, f) != 1) { fclose(f); return 0; } }
            else { int32_t pad; if (fread(&sym, 4, 1, f) != 1 || fread(&pad, 4, 1, f) != 1 || fread(&c64, 8, 1, f) != 1) { fclose(f); return 0; } r.cnt = c64; }
            r.sym = sym;
        }
        fclose(f); q = qq; d = dd; return 1;
    }
};

static string dec(U256 x) {
    if (x.zero()) return "0";
    string s;
    while (!x.zero()) {
        u128 rem = 0;
        for (int i = 3; i >= 0; i--) { u128 cur = (rem << 64) | x.w[i]; x.w[i] = (uint64_t)(cur / 10); rem = cur % 10; }
        s += char('0' + (int)rem);
    }
    reverse(s.begin(), s.end()); return s;
}
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

// K = 1..6 with and without the back symbol, `each` seconds apiece, round robin in slices; furthest first
static vector<unique_ptr<Sim>> probe(double each, uint64_t mx, int nb) {
    vector<unique_ptr<Sim>> sims; vector<double> used;
    for (int k = 1; k <= 6; k++) for (int b = 0; b < nb; b++) { sims.emplace_back(new Sim(k, b)); used.push_back(0); }
    const uint64_t slice = 200000;
    while (true) {
        bool any = false, ended = false;
        for (auto &s : sims) if (!s->live() && !s->overflow_) ended = true;
        if (ended) break;
        for (size_t i = 0; i < sims.size(); i++) {
            Sim &s = *sims[i];
            if (used[i] >= each || !s.live() || s.nmacro >= mx) continue;
            any = true;
            double t = now();
            s.run(min(mx, s.nmacro + slice));
            used[i] += now() - t;
        }
        if (!any) break;
    }
    stable_sort(sims.begin(), sims.end(), [](const unique_ptr<Sim> &a, const unique_ptr<Sim> &b) {
        bool ea = a->halted || a->nonhalt, eb = b->halted || b->nonhalt;
        if (ea != eb) return ea;
        return a->steps > b->steps;
    });
    return sims;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: rleaccel MACHINE K MAX_MACRO [checkpoint [seconds]]   (K = 1..6, 1b..6b, 1b2..6b4, auto or auto2)\n"); return 2; }
    if (!parse(argv[1])) { fprintf(stderr, "cannot parse machine\n"); return 2; }
    uint64_t mx = strpbrk(argv[3], "eE.") ? (uint64_t)strtod(argv[3], 0) : strtoull(argv[3], 0, 10);
    unique_ptr<Sim> sp;
    size_t maxev = 1000;
    const char *ck = 0; long every = 900; bool dump = false; double probe_each = 2, limit = 0;
    int npos = 0;
    for (int i = 4; i < argc; i++) {
        if (strcmp(argv[i], "--tape") == 0) dump = true;
        else if (strcmp(argv[i], "--seconds") == 0 && i + 1 < argc) limit = atof(argv[++i]);
        else if (strcmp(argv[i], "--probe") == 0 && i + 1 < argc) probe_each = atof(argv[++i]);
        else if (strcmp(argv[i], "--maxev") == 0 && i + 1 < argc) maxev = atol(argv[++i]);
        else if (npos == 0) { ck = argv[i]; npos++; }
        else if (npos == 1) { every = atol(argv[i]); npos++; }
        else { fprintf(stderr, "unexpected argument %s\n", argv[i]); return 2; }
    }
    double t0 = now();
    if (strcmp(argv[2], "auto") == 0 || strcmp(argv[2], "auto2") == 0) {
        if (ck) { fprintf(stderr, "no checkpoint with K = auto: give the K the probe chose\n"); return 2; }
        auto ranked = probe(probe_each, mx, strcmp(argv[2], "auto2") == 0 ? 3 : 2);
        printf("probe:");
        for (auto &r : ranked) printf(" %s:%.2f%s", r->label().c_str(), !r->steps.zero() ? log10(r->steps.dbl()) : 0.0,
                                      r->halted ? "H" : r->nonhalt ? "N" : r->overflow_ ? "O" : "");
        printf("\n"); fflush(stdout);
        sp = move(ranked[0]);
    } else {
        char *e; long k = strtol(argv[2], &e, 10);
        int w = 0;
        if (*e == 'b') { w = e[1] ? (int)strtol(e + 1, &e, 10) : 1; if (*e == 'b') e++; }
        if (k < 1 || k > 6 || *e || w < 0 || w > 4) { fprintf(stderr, "K must be 1..6, optionally with a trailing b (one block carried behind the head) or bW (W = 2..4 blocks), or auto / auto2\n"); return 2; }
        sp.reset(new Sim((int)k, w));
        if (ck && sp->load(ck) < 0) { fprintf(stderr, "checkpoint %s is for another K\n", ck); return 2; }
    }
    Sim &s = *sp; s.maxev = maxev;
    time_t last = time(0);
    while (s.nmacro < mx && s.live() && !(limit > 0 && now() - t0 >= limit)) {
        if (s.ev.size() >= s.maxev) break;
        uint64_t nxt = s.nmacro + 200000; if (nxt > mx) nxt = mx;
        s.run(nxt);
        if (ck && (time(0) - last >= every || !s.live() || s.nmacro >= mx)) {
            last = time(0); s.save(ck);
            printf("macro %llu steps %s cells %s\n", (unsigned long long)s.nmacro, dec(s.steps).c_str(), dec(s.width()).c_str()); fflush(stdout);
        }
    }
    printf("%s", argv[1]);
    for (auto &e : s.ev) printf(" %s", e.c_str());
    printf(" | log10steps=%.2f halted=%d nonhalt=%s nev=%zu K=%s\n", s.steps.zero() ? 0.0 : log10(s.steps.dbl()), s.halted,
           s.nonhalt ? "y" : s.overflow_ ? "overflow" : "", s.ev.size(), s.label().c_str());
    return 0;
}
