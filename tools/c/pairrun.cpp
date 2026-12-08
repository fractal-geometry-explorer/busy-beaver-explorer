// pairrun: follow an inserted-word pair (holdouts/EQUIVALENCES.md, GoodPair) far past cell-level reach.
//
// Two runs of ONE table, from blank tape in states SHORT and LONG, are run with the exact accelerator of
// tools/c/rleaccel.cpp (K-cell blocks with a back symbol, chain steps, cycle jumps proved before use).  K must divide
// the word length, and the short run's blocks are aligned so that, while the coupling holds, both runs have the same
// blocks on each side of the word.  At "end visits" (the head facing the blank background at either end, block level)
// the short run's tape S and the long run's tape T are compared cell by cell by polynomial hashes of the run lists:
// the coupling holds there iff the states agree and T is S with exactly |word| cells inserted (T[0:p] = S[0:p] and the
// rest of T is the rest of S, for some p).  This is the relation `Rel` of tools/lean/TM/Insert.lean at those moments;
// `Good` keeps `Rel` true, so a failed comparison shows that GoodPair is false (on this run; the accelerator is
// trusted code, not Lean).  A passed comparison is evidence, not a proof, that GoodPair held up to there.
//
//   g++ -O2 -o pairrun pairrun.cpp      (rleaccel.cpp must be in the same folder)
//   ./pairrun TABLE SHORT NSHORT LONG NLONG WORDLEN K MAX_STEPS [--every N] [--seconds S]
//
//   SHORT/NSHORT, LONG/NLONG: the starting relation of the Insert_*.lean file (as for tools/c/inscheck.c): the short
//   run after NSHORT steps from state SHORT is the long run after NLONG steps from LONG minus one word right or left of
//   the head; only the head offset matters here (the word's place is found by the comparison).
//   --check: only load the checkpoint in $LR_CKPT and check it (for longrun --verify).
//   --every N: compare at every N-th end visit of the short run (default 1; the long run is matched by tape width).
//   Checkpoints: if $LR_CKPT is set (tools/longrun), state is saved there every 5 minutes and resumed from there.
//   Output lines: "match", "check" (every 2^k-th comparison and every 60 s), "BREAK" with both tapes' neighbourhood of
//   the first difference, "END".
#define main rleaccel_main
#include "rleaccel.cpp"
#undef main
#include <signal.h>
#include <stdarg.h>

typedef unsigned long long ull;
static const ull P61 = (1ULL << 61) - 1;
static inline ull mmul(ull a, ull b) { u128 z = (u128)a * b; ull lo = (ull)(z & P61), hi = (ull)(z >> 61); ull r = lo + hi; return r >= P61 ? r - P61 : r; }
static inline ull madd(ull a, ull b) { ull r = a + b; return r >= P61 ? r - P61 : r; }
static inline ull msub(ull a, ull b) { return a >= b ? a - b : a + P61 - b; }
static ull mpow(ull b, u128 e) { e %= (P61 - 1); ull r = 1; while (e) { if (e & 1) r = mmul(r, b); b = mmul(b, b); e >>= 1; } return r; }
static ull minv(ull a) { return mpow(a, (u128)(P61 - 2)); }
static const ull HB = 0x1234567890ABCDEULL % P61;
static int KK;
static ull HBK, GDEN_INV, hpart[64][7];   // hpart[b][r]: hash of the first r cells of block b

static void hinit(int K) {
    KK = K; HBK = mpow(HB, K); GDEN_INV = minv(msub(HBK, 1));
    for (int b = 0; b < (1 << K); b++) {
        ull h = 0, p = 1; hpart[b][0] = 0;
        for (int i = 0; i < K; i++) { int c = (b >> (K - 1 - i)) & 1; h = madd(h, mmul(c + 1, p)); p = mmul(p, HB); hpart[b][i + 1] = h; }
    }
}
// sum_{j<n} B^{Kj}
static ull geo(u128 n) { return mmul(msub(mpow(HBK, n), 1), GDEN_INV); }

// a tape as a list of block runs left to right, with prefix hashes
struct HTape {
    vector<int> sym; vector<u128> cnt; vector<u128> off; vector<ull> pre; u128 len = 0; ull total = 0;
    void build(const vector<Run> &runs) {   // runs left to right, no INF
        sym.clear(); cnt.clear(); off.clear(); pre.clear(); len = 0; total = 0;
        for (const Run &r : runs) {
            off.push_back(len); pre.push_back(total); sym.push_back(r.sym); cnt.push_back((u128)r.cnt);
            total = madd(total, mmul(mpow(HB, len), mmul(hpart[r.sym][KK], geo((u128)r.cnt))));
            len += (u128)r.cnt * KK;
        }
    }
    // hash of the first x cells
    ull prefix(u128 x) const {
        if (x >= len) return total;
        size_t lo = 0, hi = off.size();   // last run with off <= x
        while (hi - lo > 1) { size_t m = (lo + hi) / 2; if (off[m] <= x) lo = m; else hi = m; }
        u128 rel = x - off[lo]; u128 m = rel / KK; int r = (int)(rel % KK);
        ull h = mmul(hpart[sym[lo]][KK], geo(m));
        h = madd(h, mmul(mpow(HB, m * KK), hpart[sym[lo]][r]));
        return madd(pre[lo], mmul(mpow(HB, off[lo]), h));
    }
    int cell(u128 x) const {
        size_t lo = 0, hi = off.size();
        while (hi - lo > 1) { size_t m = (lo + hi) / 2; if (off[m] <= x) lo = m; else hi = m; }
        u128 rel = x - off[lo]; int r = (int)(rel % KK);
        return (sym[lo] >> (KK - 1 - r)) & 1;
    }
    // hash of cells [a, len) divided by B^a
    ull suffix_norm(u128 a) const { return mmul(msub(total, prefix(a)), mpow(minv(HB), a)); }
};

// the cells between the blank ends, left to right, with the carried block put back (as Sim::tape), and the head's
// cell index in that list; trims blank cells at both ends of the tape but not between the head and the tape
struct Snap { vector<Run> runs; int side; int st; };
static Snap snap(const Sim &s) {
    vector<Run> l = s.L, r = s.R;
    if (s.back) {
        vector<Run> &side = s.d == 1 ? l : r;
        for (int i = s.bw - 1; i >= 0; i--) {
            int b = s.backblock(i);
            if (side.back().sym != b) side.push_back(Run{b, 1});
            else if (side.back().cnt != INF) side.back().cnt++;
        }
    }
    Snap o; o.st = s.base_state(); o.side = s.d;
    for (size_t i = 1; i < l.size(); i++) o.runs.push_back(l[i]);
    for (size_t i = r.size(); i-- > 1;) o.runs.push_back(r[i]);
    // trim whole-zero blocks at the far end only (the end the head is not at): at an end visit the head side is
    // the blank background itself, so nothing is on that side; on the far side zero blocks are background
    if (s.d == 1) { size_t k = 0; while (k < o.runs.size() && o.runs[k].sym == 0) k++; o.runs.erase(o.runs.begin(), o.runs.begin() + k); }
    else { while (!o.runs.empty() && o.runs.back().sym == 0) o.runs.pop_back(); }
    // merge equal neighbours
    vector<Run> m; for (auto &x : o.runs) { if (!m.empty() && m.back().sym == x.sym) m.back().cnt += x.cnt; else m.push_back(x); }
    o.runs = m; return o;
}
static bool at_end(const Sim &s) {
    return (s.d == 1 && s.R.size() == 1 && s.R[0].cnt == INF) || (s.d == -1 && s.L.size() == 1 && s.L[0].cnt == INF);
}
// one macro step (or rule application); returns true at the first macro step of an end visit
static bool step1(Sim &s, bool &wasend) {
    // a macro step or rule application changes each stack by at most W runs, so while both stacks hold more runs
    // than that many steps can remove, a batch of macro steps cannot reach a blank end (and run() has less overhead)
    size_t nb = s.L.size() < s.R.size() ? s.L.size() : s.R.size();
    uint64_t b = nb > (size_t)(2 * W + 4) ? (nb - 2 * W - 4) / (W + 1) : 1;
    if (b < 1) b = 1; if (b > 4096) b = 4096;
    if (wasend) b = 1;
    s.run(s.nmacro + b);
    bool e = at_end(s); bool r = e && !wasend; wasend = e; return r;
}

// direct cell-level start: run TABLE from state st for n steps; then continue until the head enters a block of the
// alignment (boundaries at x with (x + shift) % K == 0) from a neighbouring block; build the Sim there
static int TT[6][2][3]; static bool TH[6][2];
static void init_sim(Sim &s, int st, long long n, long long shift, long long *outhead, long long *outsteps) {
    const int N = 1 << 16; vector<char> t(N, 0); long long h = N / 2, steps = 0; int q = st;
    auto mod = [&](long long x) { long long m = x % KK; return m < 0 ? m + KK : m; };
    long long head_at_n = 0;
    while (true) {
        if (steps == n) head_at_n = h - N / 2;
        if (steps >= n) {
            // is the head on the first cell of a block (coming from the left) or the last cell (coming from the right)?
            // we track the previous move
        }
        int c = t[h]; if (TH[q][c]) { fprintf(stderr, "halts during start\n"); exit(2); }
        long long ph = h;
        t[h] = TT[q][c][0]; h += TT[q][c][1]; q = TT[q][c][2]; steps++;
        if (steps > n) {
            long long x = h - N / 2 + shift;
            bool enter_r = h > ph && mod(x) == 0, enter_l = h < ph && mod(x + 1) == 0;
            if (enter_r || enter_l) {
                // blocks: block index of cell y: floor((y - N/2 + shift) / K)
                auto bidx = [&](long long y) { long long v = y - N / 2 + shift; return v >= 0 ? v / KK : -((-v + KK - 1) / KK); };
                long long hb = bidx(h), lo = bidx(N / 4), hi = bidx(3 * N / 4);
                auto blk = [&](long long b) { int v = 0; long long y0 = b * KK + N / 2 - shift; for (int i = 0; i < KK; i++) v = v * 2 + t[y0 + i]; return v; };
                s.L.assign(1, Run{0, INF}); s.R.assign(1, Run{0, INF});
                auto push = [&](vector<Run> &st_, int v) { if (st_.back().sym == v) { if (st_.back().cnt != INF) st_.back().cnt++; } else st_.push_back(Run{v, 1}); };
                if (enter_r) {   // back block = hb-1, R top = hb
                    for (long long b = lo; b <= hb - 2; b++) push(s.L, blk(b));
                    for (long long b = hi; b >= hb; b--) push(s.R, blk(b));
                    s.q = (q << KK) | blk(hb - 1); s.d = 1;
                } else {         // back block = hb+1, L top = hb
                    for (long long b = lo; b <= hb; b++) push(s.L, blk(b));
                    for (long long b = hi; b >= hb + 2; b--) push(s.R, blk(b));
                    s.q = (q << KK) | blk(hb + 1); s.d = -1;
                }
                // drop blank runs next to the INF background (they are background)
                for (vector<Run> *v : {&s.L, &s.R}) if (v->size() > 1 && (*v)[1].sym == 0) v->erase(v->begin() + 1);
                s.steps = U256::of((i128)steps);
                *outhead = head_at_n; *outsteps = steps; return;
            }
        }
    }
}

static string tape_window(const HTape &t, u128 at, int w) {
    string o; u128 a = at > (u128)w ? at - w : 0;
    for (u128 x = a; x < at + w && x < t.len; x++) { if (x == at) o += '['; o += char('0' + t.cell(x)); if (x == at) o += ']'; }
    return o;
}

static u128 lo128(const U256 &x) { return (u128)x.w[0] | ((u128)x.w[1] << 64); }
static string LOGTXT;   // notable lines, kept in $LR_CKPT/log.txt
static void say(const char *fmt, ...) {
    char buf[4096]; va_list ap; va_start(ap, fmt); vsnprintf(buf, sizeof buf, fmt, ap); va_end(ap);
    fputs(buf, stdout); fflush(stdout); LOGTXT += buf;
}
static volatile sig_atomic_t gotterm = 0;
static void onterm(int) { gotterm = 1; }

int main(int argc, char **argv) {
    if (argc < 9) { fprintf(stderr, "usage: pairrun TABLE SHORT NSHORT LONG NLONG WORDLEN K MAX_STEPS [--every N] [--seconds S]\n"); return 2; }
    if (!parse(argv[1])) { fprintf(stderr, "cannot parse\n"); return 2; }
    for (int i = 0; i < NST; i++) for (int b = 0; b < 2; b++) { TH[i][b] = Thalt[i][b]; for (int j = 0; j < 3; j++) TT[i][b][j] = T[i][b][j]; }
    int ss = argv[2][0] - 'A', ls = argv[4][0] - 'A'; long long nsh = atoll(argv[3]), nlo = atoll(argv[5]);
    int wl = atoi(argv[6]), K = atoi(argv[7]); double maxsteps = atof(argv[8]);
    long long every = 1; double secs = 0; bool checkonly = false;
    for (int i = 9; i < argc; i++) {
        if (!strcmp(argv[i], "--every") && i + 1 < argc) every = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--seconds") && i + 1 < argc) secs = atof(argv[++i]);
        else if (!strcmp(argv[i], "--check")) checkonly = true;
    }
    if (wl % K) { fprintf(stderr, "K must divide the word length\n"); return 2; }
    hinit(K);
    signal(SIGTERM, onterm);
    const char *ck = getenv("LR_CKPT");
    string fs = ck ? string(ck) + "/short.rle" : "", fl = ck ? string(ck) + "/long.rle" : "", fm = ck ? string(ck) + "/meta.txt" : "";
    Sim S(K, 1), L(K, 1);
    // counters kept in meta
    ull nev = 0, nchk = 0, armed = 0; long long shiftS = 0; long long lastextra = 0;   // long steps - short steps at the last match (never decreases)
    bool resumed = false;
    if (ck) {
        FILE *f = fopen(fm.c_str(), "r");
        FILE *g = fopen((string(ck) + "/log.txt").c_str(), "r");
        if (g) { char b[4096]; size_t n; while ((n = fread(b, 1, sizeof b, g)) > 0) LOGTXT.append(b, n); fclose(g); }
        if (f) {
            if (fscanf(f, "%llu %llu %llu %lld %lld", &nev, &nchk, &armed, &shiftS, &lastextra) == 5 && S.load(fs.c_str()) == 1 && L.load(fl.c_str()) == 1) resumed = true;
            fclose(f);
            if (!resumed) { fprintf(stderr, "bad checkpoint\n"); return 2; }
            say("resumed: events %llu checks %llu short steps %s long steps %s\n", nev, nchk, dec(S.steps).c_str(), dec(L.steps).c_str());
        }
    }
    if (checkonly) {   // longrun --verify: the checkpoint loads and both runs are live (the long run waits at the
                       // last comparison while the short one runs on, so their states need not agree)
        if (!resumed) return ck ? 0 : 2;   // nothing to check (fresh start)
        bool ok = S.live() && L.live() && S.K == K && L.K == K && !(L.steps < U256::of((i128)lastextra));
        printf("checkpoint %s\n", ok ? "ok" : "BAD"); return ok ? 0 : 2;
    }
    if (!resumed) {
        // head offset c = (long head after NLONG) - (short head after NSHORT); with the short run's block boundaries at
        // x + c = 0 mod K, the long run's are at 0 mod K, the same cells relative to the head left of the word
        long long hL, hS, sL, sS;
        init_sim(L, ls, nlo, 0, &hL, &sL);
        // first find hS with shift 0 (the start run is deterministic), then rebuild with the right shift
        init_sim(S, ss, nsh, 0, &hS, &sS);
        shiftS = hL - hS;
        init_sim(S, ss, nsh, shiftS, &hS, &sS);
        say("start: short %c+%lld long %c+%lld head offset %lld; sims built at steps %lld / %lld\n", 'A' + ss, nsh, 'A' + ls, nlo, shiftS, sS, sL);
    }
    fflush(stdout);
    double t0 = now(), lastck = now(), lastpr = now();
    bool wS = at_end(S), wL = at_end(L);
    HTape hs, ht;
    auto save = [&]() {
        if (!ck) return;
        S.save(fs.c_str()); L.save(fl.c_str());
        string tmp = fm + ".tmp"; FILE *f = fopen(tmp.c_str(), "w"); fprintf(f, "%llu %llu %llu %lld %lld\n", nev, nchk, armed, shiftS, lastextra); fclose(f); rename(tmp.c_str(), fm.c_str());
        { string lt = string(ck) + "/log.txt.tmp"; FILE *g = fopen(lt.c_str(), "w"); fputs(LOGTXT.c_str(), g); fclose(g); rename(lt.c_str(), (string(ck) + "/log.txt").c_str()); }
        string pr = string(ck) + "/PROGRESS.tmp"; f = fopen(pr.c_str(), "w");
        fprintf(f, "short steps %s long steps %s events %llu checks %llu %s\n", dec(S.steps).c_str(), dec(L.steps).c_str(), nev, nchk, armed ? "coupled" : "not yet matched"); fclose(f);
        rename(pr.c_str(), (string(ck) + "/PROGRESS").c_str());
        string cm = string(ck) + "/COMMIT.tmp"; f = fopen(cm.c_str(), "w"); fprintf(f, "%llu\n", nev); fclose(f); rename(cm.c_str(), (string(ck) + "/COMMIT").c_str());
    };
    U256 lim = U256::of((i128)maxsteps);
    int ret = 0;
    while (true) {
        if (!S.live() || !L.live()) {   // a halt or an overflow of the accelerator's counts
            say("END: a run stopped: short %s long %s (halted %d %d, nonhalt %s %s, overflow %d %d)\n", dec(S.steps).c_str(), dec(L.steps).c_str(), S.halted, L.halted,
                   S.nonhalt ? S.nonhalt : "-", L.nonhalt ? L.nonhalt : "-", S.overflow_, L.overflow_);
            ret = 0; break;
        }
        if (!(S.steps < lim)) { say("END: reached %s short steps, coupled at every comparison (%llu comparisons, %llu end visits)\n", dec(S.steps).c_str(), nchk, nev); ret = 0; break; }
        if (gotterm || (secs > 0 && now() - t0 > secs)) { save(); say("STOP (time): short steps %s\n", dec(S.steps).c_str()); ret = 10; break; }
        if (now() - lastck > 300) { save(); lastck = now(); }
        if (!step1(S, wS)) continue;
        nev++;
        if (armed && (nev % every)) continue;
        // match: advance the long run to an end visit with the same side, state and width + wl
        Snap a = snap(S);
        u128 wa = 0; for (auto &r : a.runs) wa += (u128)r.cnt * K;
        Snap b; u128 wb = 0; bool found = false;
        // the long run is at most at the matching visit; run it forward
        for (long long guard = 0; ; guard++) {
            if (wL) {
                b = snap(L); wb = 0; for (auto &r : b.runs) wb += (u128)r.cnt * K;
                // the long run's matching visit comes at least lastextra steps after the short one's (a crossing of
                // the word costs the long run extra steps, a shift none)
                bool late = !(L.steps < S.steps + U256::of((i128)lastextra));
                if (late && b.side == a.side && b.st == a.st && wb == wa + wl) { found = true; break; }
                if (wb > wa + wl + 2 * (u128)K) break;
            }
            if (!L.live()) break;
            // step the long run to its next end visit
            bool e; do { e = step1(L, wL); } while (!e && L.live());
            if (!L.live()) break;
        }
        bool ok = false; u128 p = 0, sfx = 0;
        if (found) {
            hs.build(a.runs); ht.build(b.runs);
            // longest common prefix of S and T (at most |S|)
            u128 lo = 0, hi = hs.len;
            while (lo < hi) { u128 m = lo + (hi - lo + 1) / 2; if (hs.prefix(m) == ht.prefix(m)) lo = m; else hi = m - 1; }
            p = lo;
            // longest common suffix (aligned at the right ends)
            lo = 0; hi = hs.len;
            while (lo < hi) { u128 m = lo + (hi - lo + 1) / 2; if (hs.suffix_norm(hs.len - m) == ht.suffix_norm(ht.len - m)) lo = m; else hi = m - 1; }
            sfx = lo;
            ok = p + sfx >= hs.len;
            if (ok) lastextra = (long long)(lo128(L.steps) - lo128(S.steps));
        }
        nchk++;
        if (!armed) {
            if (ok) { armed = 1; say("match: end visit %llu, short steps %s long steps %s, width %s, word between cells %s and %s from the left\n", nev, dec(S.steps).c_str(), dec(L.steps).c_str(), dec(hs.len).c_str(), dec(hs.len - sfx).c_str(), dec(p).c_str()); fflush(stdout); }
            else if (nev > 1000) { printf("no match in the first 1000 end visits\n"); return 2; }
            continue;
        }
        bool pr = (nchk & (nchk - 1)) == 0 || now() - lastpr > 60;
        if (!ok) {
            say("BREAK at end visit %llu (comparison %llu): short steps %s long steps %s side %d state %c\n", nev, nchk, dec(S.steps).c_str(), dec(L.steps).c_str(), a.side, 'A' + a.st);
            if (!found) say("  no long end visit with the same side, state and width %s + %d (last long visit: side %d state %c width %s)\n", dec(wa).c_str(), wl, b.side, 'A' + b.st, dec(wb).c_str());
            else {
                say("  widths %s / %s, common prefix %s, common suffix %s\n", dec(hs.len).c_str(), dec(ht.len).c_str(), dec(p).c_str(), dec(sfx).c_str());
                say("  short near first difference: %s\n  long  near first difference: %s\n", tape_window(hs, p, 60).c_str(), tape_window(ht, p, 60).c_str());
                u128 qs = hs.len - sfx, qt = ht.len - sfx;
                say("  short near last difference:  %s\n  long  near last difference:  %s\n", tape_window(hs, qs, 60).c_str(), tape_window(ht, qt, 60).c_str());
            }
            save(); ret = 0; break;   // finished: the result is in log.txt
        }
        if (pr) {
            lastpr = now();
            say("check %llu: end visit %llu short steps %s long steps %s width %s word in [%s, %s] (right end at %s) %.0fs\n", nchk, nev, dec(S.steps).c_str(), dec(L.steps).c_str(), dec(hs.len).c_str(),
                   dec(hs.len - sfx).c_str(), dec(p).c_str(), dec(hs.len).c_str(), now() - t0);
            fflush(stdout);
        }
    }
    if (ret != 10) save();
    return ret;
}
