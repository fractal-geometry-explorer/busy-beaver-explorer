// sweep.cpp: block run-length macro simulator for sweeping BB(6) holdouts to very long step counts,
// detecting late translated cyclers (edge-anchored repeats at record visits), halts, in-block loops,
// and "skeleton" recurrences (same run structure, counts shifting by a constant vector).
//
//   sweep one MACHINE STEPS [K]          test run, prints the result line
//   sweep pick MACHINE                   choose block size K
//   sweep run MACHINES_FILE TIERS        longrun job mode (state in $LR_CKPT), TIERS e.g. 1e10,1e11,1e12,1e13
//
// Model: tape is a lattice of K-cell blocks; head sits on a block boundary hpos facing dir.
// dir=R: about to enter block hpos (top of R stack) from its left; dir=L: about to enter block hpos-1 (top of L).
// A macro step runs the machine inside one block until it leaves; a chain step does a whole run of n equal blocks
// when the block transition returns the same state leaving on the far side.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <csignal>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <unistd.h>
#include <sys/stat.h>
#include <zlib.h>
using namespace std;
typedef int64_t i64; typedef uint64_t u64; typedef uint32_t u32;

struct Run { u64 n : 52; u64 b : 12; };  // 8 bytes: big tapes reach 10^8 runs
static int NST, K; static int T[8][2][3]; static bool H[8][2];
struct Tr { i64 steps; int nb, nq, ndir, kind; }; // kind 0 ok, 1 halt, 2 loop
static vector<Tr> memo; static vector<char> have;
static volatile sig_atomic_t stopflag = 0;
static void onterm(int) { stopflag = 1; }

static bool parse(const char *m) {
    int q = 0; const char *p = m;
    while (*p) {
        for (int b = 0; b < 2; b++) {
            if (!p[0] || !p[1] || !p[2]) return false;
            if (p[0] == '-' || p[2] == 'Z' || p[2] == 'H') H[q][b] = true;
            else { H[q][b] = false; T[q][b][0] = p[0] - '0'; T[q][b][1] = p[1] == 'R' ? 1 : -1; T[q][b][2] = p[2] - 'A'; }
            p += 3;
        }
        q++; if (*p == '_') p++;
    }
    NST = q; return q > 0 && q <= 8;
}
static inline size_t midx(int q, int d, u32 b) { return ((size_t)(q * 2 + d) << K) | b; }
static const Tr &trans(int q, int d, u32 b) {   // d: 0 = enter from left (moving R), 1 = enter from right
    size_t i = midx(q, d, b);
    if (have[i]) return memo[i];
    Tr t; t.kind = 0; int pos = d ? K - 1 : 0; u32 bl = b; i64 s = 0; i64 lim = (i64)NST * K * (1LL << K) * 2 + 10;
    int st = q;
    for (;;) {
        int sym = (bl >> pos) & 1;
        if (H[st][sym]) { t.kind = 1; t.steps = s + 1; t.nb = bl; t.nq = st; t.ndir = 0; break; }
        int w = T[st][sym][0], mv = T[st][sym][1]; int ns = T[st][sym][2];
        bl = (bl & ~(1u << pos)) | ((u32)w << pos); s++; pos += mv; st = ns;
        if (pos < 0) { t.ndir = 1; break; }      // left out of block
        if (pos >= K) { t.ndir = 0; break; }     // right out of block
        if (s > lim) { t.kind = 2; t.steps = s; t.nb = bl; t.nq = st; t.ndir = 0; break; }
    }
    if (t.kind == 0) { t.steps = s; t.nb = bl; t.nq = st; }
    memo[i] = t; have[i] = 1; return memo[i];
}

static inline void push(vector<Run> &S, u32 b, u64 n) {
    if (!S.empty() && S.back().b == b) S.back().n += n;
    else if (S.empty() && b == 0) { /* blank beyond the stack */ }
    else S.push_back({n, b});
}

struct Sim {
    string name; int K;
    vector<Run> L, R; int q = 0, dir = 0; i64 hpos = 0, lo = 0, hi = 0; // lo..hi-1 visited blocks
    u64 steps = 0, macro = 0;
    int result = 0;  // 0 running, 1 halt, 2 TC, 3 in-block loop, 4 runaway, 5 overflow
    string info;
    // TC detection
    i64 mb[2] = {0, 0}; u64 nev[2] = {0, 0}, lastbig[2][2] = {{0, 0}, {0, 0}}; u64 lastrec[2] = {0, 0};
    unordered_map<u64, pair<u64, u64>> ev[2][2]; // [window level][side]: key -> (event idx, step)
    unordered_map<u64, i64> evhi[2][2];
    // skeletons
    struct Sk { vector<u64> c, d; int reps; u64 step, dstep; bool rep; };
    unordered_map<u64, Sk> sk; int skcands = 0; string skfirst;
};
static int Wb[2] = {256, 4096}; // TC windows in blocks (set from cells in setK)

static u64 mix(u64 h, u64 x) { h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccdULL; return h ^ (h >> 33); }
static u64 winhash(const vector<Run> &S, int q, int W) {
    u64 h = mix(1469598103934665603ULL, q); i64 need = W; u32 lastb = 0xffffffff; u64 acc = 0;
    for (size_t i = S.size(); i-- > 0 && need > 0;) {
        u64 n = min<u64>(S[i].n, need); need -= n;
        if (S[i].b == lastb) acc += n; else { if (lastb != 0xffffffff) h = mix(mix(h, lastb), acc); lastb = S[i].b; acc = n; }
    }
    if (need > 0) { if (lastb == 0) acc += need; else { if (lastb != 0xffffffff) h = mix(mix(h, lastb), acc); lastb = 0; acc = need; } }
    h = mix(mix(h, lastb), acc);
    return h;
}

static void skeleton(Sim &s, int side) {
    size_t a = 0, b = 0;
    while (a < s.L.size() && s.L[a].b == 0) a++;
    while (b < s.R.size() && s.R[b].b == 0) b++;
    size_t nr = (s.L.size() - a) + (s.R.size() - b);
    if (nr > 400 || nr < 2) return;
    u64 h = mix(77, s.q * 4 + side * 2 + s.dir); vector<u64> c; c.reserve(nr);
    for (size_t i = a; i < s.L.size(); i++) { h = mix(h, s.L[i].b); c.push_back(s.L[i].n); }
    h = mix(h, 0xabcdef);
    for (size_t i = s.R.size(); i-- > b;) { h = mix(h, s.R[i].b); c.push_back(s.R[i].n); }
    auto it = s.sk.find(h);
    if (it == s.sk.end()) {
        if (s.sk.size() > 200000) s.sk.clear();
        s.sk[h] = {c, vector<u64>(c.size(), 0), 0, s.steps, 0, false}; return;
    }
    auto &e = it->second; if (e.c.size() != c.size()) return;
    vector<u64> d(c.size()); bool same = true;
    for (size_t i = 0; i < c.size(); i++) { d[i] = c[i] - e.c[i]; if (d[i] != e.d[i]) same = false; }
    if (same && e.reps > 0) e.reps++; else e.reps = 1;
    e.d = d; e.c = c; e.step = s.steps;
    if (e.reps >= 3 && !e.rep) {
        e.rep = true; s.skcands++;
        if (s.skfirst.empty()) {
            char buf[256]; int nz = 0; for (auto x : d) if (x) nz++;
            snprintf(buf, sizeof buf, "skel@%llu runs=%zu side=%d changing=%d", (unsigned long long)s.steps, nr, side, nz);
            s.skfirst = buf;
        }
    }
}

static bool tccheck(Sim &s, int side, int lvl, u64 j) {
    u64 key = winhash(side ? s.L : s.R, s.q, Wb[lvl]);
    auto &E = s.ev[lvl][side];
    auto it = E.find(key);
    if (it != E.end() && s.lastbig[lvl][side] <= it->second.first) {
        i64 edge = side ? s.hi : s.lo;
        i64 pedge = s.evhi[lvl][side][key];
        char buf[512];
        snprintf(buf, sizeof buf, "TC side=%s t1=%llu t2=%llu period=%llu shift_blocks=%lld ev=%llu..%llu window=%d",
                 side ? "R" : "L", (unsigned long long)it->second.second, (unsigned long long)s.steps,
                 (unsigned long long)(s.steps - it->second.second), (long long)(edge - pedge),
                 (unsigned long long)it->second.first, (unsigned long long)j, Wb[lvl]);
        s.result = 2; s.info = buf; return true;
    }
    if (E.size() > 2000000) { E.clear(); s.evhi[lvl][side].clear(); }
    E[key] = {j, s.steps}; s.evhi[lvl][side][key] = side ? s.hi : s.lo;
    return false;
}
static void record(Sim &s, int side) {
    // side 1: right edge; the tape behind the head is L. side 0: left edge, tape behind is R.
    s.nev[side]++; u64 j = s.nev[side];
    for (int l = 0; l < 2; l++) if (s.mb[side] > Wb[l]) s.lastbig[l][side] = j;
    s.mb[side] = 0; s.lastrec[side] = s.steps;
    if (tccheck(s, side, 0, j)) return;
    if ((j & 15) == 0 && tccheck(s, side, 1, j)) return;
    skeleton(s, side);
}

// run until steps >= target or result or stopflag/deadline
static void simulate(Sim &s, u64 target, time_t deadline) {
    u64 iter = 0;
    while (s.result == 0 && s.steps < target) {
        if ((++iter & 0xfffff) == 0) { if (stopflag || (deadline && time(0) >= deadline)) return; }
        s.macro++;
        if (s.dir == 0) {
            if (s.hpos >= s.hi) { s.hi = s.hpos + 1; record(s, 1); if (s.result) return; }
            u32 b; u64 n; bool inf = s.R.empty();
            if (inf) { b = 0; n = 1; } else { b = s.R.back().b; n = s.R.back().n; }
            const Tr &t = trans(s.q, 0, b);
            if (t.kind == 1) { s.steps += t.steps; s.result = 1; s.info = "HALT"; return; }
            if (t.kind == 2) { s.result = 3; s.info = "in-block loop"; return; }
            if (t.ndir == 0 && t.nq == s.q && inf) { s.result = 4; s.info = "runaway right"; return; }
            if (t.ndir == 0 && t.nq == s.q && n > 1) {
                if (n > (u64)4e18 / (t.steps + 1)) { s.result = 5; s.info = "overflow"; return; }
                s.R.pop_back(); push(s.L, t.nb, n); s.steps += n * t.steps; s.hpos += n;
            } else {
                if (!inf) { if (--s.R.back().n == 0) s.R.pop_back(); }
                s.steps += t.steps; s.q = t.nq;
                if (t.ndir == 0) { push(s.L, t.nb, 1); s.hpos++; }
                else { push(s.R, t.nb, 1); s.dir = 1; }
            }
        } else {
            if (s.hpos - 1 < s.lo) { s.lo = s.hpos - 1; record(s, 0); if (s.result) return; }
            u32 b; u64 n; bool inf = s.L.empty();
            if (inf) { b = 0; n = 1; } else { b = s.L.back().b; n = s.L.back().n; }
            const Tr &t = trans(s.q, 1, b);
            if (t.kind == 1) { s.steps += t.steps; s.result = 1; s.info = "HALT"; return; }
            if (t.kind == 2) { s.result = 3; s.info = "in-block loop"; return; }
            if (t.ndir == 1 && t.nq == s.q && inf) { s.result = 4; s.info = "runaway left"; return; }
            if (t.ndir == 1 && t.nq == s.q && n > 1) {
                if (n > (u64)4e18 / (t.steps + 1)) { s.result = 5; s.info = "overflow"; return; }
                s.L.pop_back(); push(s.R, t.nb, n); s.steps += n * t.steps; s.hpos -= n;
            } else {
                if (!inf) { if (--s.L.back().n == 0) s.L.pop_back(); }
                s.steps += t.steps; s.q = t.nq;
                if (t.ndir == 1) { push(s.R, t.nb, 1); s.hpos--; }
                else { push(s.L, t.nb, 1); s.dir = 0; }
            }
        }
        i64 d1 = s.hi - s.hpos, d0 = s.hpos - s.lo;
        if (d1 > s.mb[1]) s.mb[1] = d1;
        if (d0 > s.mb[0]) s.mb[0] = d0;
    }
}

static void setK(int k) { K = k; Wb[0] = max(64, 4096 / k); Wb[1] = max(1024, 131072 / k); memo.assign((size_t)NST * 2 << K, Tr()); have.assign((size_t)NST * 2 << K, 0); }

static int pickK(const string &m) {
    // try block sizes on a short run, keep the fastest by wall time
    int best = 1; double bt = 1e18;
    for (int k : {1, 2, 3, 4, 5, 6, 8, 10, 12}) {
        setK(k); Sim s; s.K = k; clock_t c = clock();
        simulate(s, 30000000, 0);
        double t = (double)(clock() - c) / CLOCKS_PER_SEC;
        if (s.result) return -k; // decided early; caller handles
        if (t < bt * 0.97) { bt = t; best = k; }
    }
    return best;
}

static string resname(int r) { const char *n[] = {"RUN", "HALT", "TC", "LOOP", "RUNAWAY", "OVERFLOW"}; return n[r]; }
static string line(const Sim &s, double secs) {
    char buf[1024];
    snprintf(buf, sizeof buf, "%s\tK=%d\t%s\tsteps=%llu\tmacro=%llu\tcells=[%lld,%lld)\truns=%zu\tlastrecL=%llu\tlastrecR=%llu\tskel=%d\t%s\t%s\tsecs=%.1f",
             s.name.c_str(), s.K, resname(s.result).c_str(), (unsigned long long)s.steps, (unsigned long long)s.macro,
             (long long)s.lo * s.K, (long long)s.hi * s.K, s.L.size() + s.R.size(), (unsigned long long)s.lastrec[0],
             (unsigned long long)s.lastrec[1], s.skcands, s.skfirst.c_str(), s.info.c_str(), secs);
    return buf;
}

// ---- state files (varint packed) ----
static void pv(string &o, u64 x) { while (x >= 128) { o.push_back((char)(x & 127 | 128)); x >>= 7; } o.push_back((char)x); }
static u64 gv(const string &s, size_t &i) { u64 x = 0; int sh = 0; for (;;) { unsigned char c = s[i++]; x |= (u64)(c & 127) << sh; if (!(c & 128)) break; sh += 7; } return x; }
static void zz(string &o, i64 x) { pv(o, ((u64)x << 1) ^ (u64)(x >> 63)); }
static i64 gz(const string &s, size_t &i) { u64 u = gv(s, i); return (i64)(u >> 1) ^ -(i64)(u & 1); }
static string pack(const Sim &s) {
    string o = "SW1"; pv(o, s.K); pv(o, s.q); pv(o, s.dir); zz(o, s.hpos); zz(o, s.lo); zz(o, s.hi); pv(o, s.steps); pv(o, s.macro);
    pv(o, s.lastrec[0]); pv(o, s.lastrec[1]); pv(o, s.skcands);
    pv(o, s.L.size()); for (auto &r : s.L) { pv(o, r.b); pv(o, r.n); }
    pv(o, s.R.size()); for (auto &r : s.R) { pv(o, r.b); pv(o, r.n); }
    return o;
}
// states over 1 MB are stored zlib-compressed: "SWZ" + varint raw length + deflate stream
static string zpack(const string &raw) {
    if (raw.size() < (1u << 20)) return raw;
    uLongf n = compressBound(raw.size()); string o = "SWZ"; pv(o, raw.size()); size_t h = o.size(); o.resize(h + n);
    if (compress2((Bytef *)&o[h], &n, (const Bytef *)raw.data(), raw.size(), 1) != Z_OK) return raw;
    o.resize(h + n); return o;
}
static bool unzpack(const string &z, string &raw) {
    if (z.size() < 3 || z.compare(0, 3, "SWZ")) { raw = z; return true; }
    size_t i = 3; u64 n = gv(z, i); raw.resize(n); uLongf m = n;
    return uncompress((Bytef *)&raw[0], &m, (const Bytef *)z.data() + i, z.size() - i) == Z_OK && m == n;
}
static bool unpack(Sim &s, const string &dz) {
    string d; if (!unzpack(dz, d)) return false;
    if (d.size() < 3 || d.compare(0, 3, "SW1")) return false; size_t i = 3;
    s.K = gv(d, i); s.q = gv(d, i); s.dir = gv(d, i); s.hpos = gz(d, i); s.lo = gz(d, i); s.hi = gz(d, i); s.steps = gv(d, i); s.macro = gv(d, i);
    s.lastrec[0] = gv(d, i); s.lastrec[1] = gv(d, i); s.skcands = gv(d, i);
    u64 n = gv(d, i); s.L.resize(n); for (auto &r : s.L) { r.b = gv(d, i); r.n = gv(d, i); }
    n = gv(d, i); s.R.resize(n); for (auto &r : s.R) { r.b = gv(d, i); r.n = gv(d, i); }
    return i == d.size();
}
static bool readf(const string &p, string &d) { FILE *f = fopen(p.c_str(), "rb"); if (!f) return false; d.clear(); char b[1 << 16]; size_t n; while ((n = fread(b, 1, sizeof b, f)) > 0) d.append(b, n); fclose(f); return true; }
static void writef(const string &p, const string &d) {
    string t = p + ".tmp"; FILE *f = fopen(t.c_str(), "wb"); if (!f) { perror(t.c_str()); exit(1); }
    fwrite(d.data(), 1, d.size(), f); fflush(f); fsync(fileno(f)); fclose(f);
    if (rename(t.c_str(), p.c_str())) { perror("rename"); exit(1); }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
    string mode = argv[1];
    if (mode == "one" || mode == "pick") {
        if (!parse(argv[2])) { fprintf(stderr, "bad machine\n"); return 1; }
        int k = argc > 4 ? atoi(argv[4]) : pickK(argv[2]);
        if (mode == "pick") { printf("%d\n", k); return 0; }
        if (k < 0) k = -k;
        u64 target = (u64)atof(argv[3]); setK(k); Sim s; s.name = argv[2]; s.K = k;
        clock_t c = clock(); simulate(s, target, 0);
        printf("%s\n", line(s, (double)(clock() - c) / CLOCKS_PER_SEC).c_str()); return 0;
    }
    if (mode != "run") return 1;
    signal(SIGTERM, onterm); signal(SIGINT, onterm);
    const char *ck = getenv("LR_CKPT"); string dir = ck ? ck : "ckpt"; mkdir(dir.c_str(), 0755);
    time_t deadline = 0; // the wrapper ends a chunk with SIGTERM; we checkpoint and exit then
    vector<string> ms; { FILE *f = fopen(argv[2], "r"); char b[256]; while (f && fscanf(f, "%255s", b) == 1) ms.push_back(b); if (f) fclose(f); }
    vector<u64> tiers; { string t = argv[3]; size_t p = 0; while (p < t.size()) { size_t e = t.find(',', p); if (e == string::npos) e = t.size(); tiers.push_back((u64)atof(t.substr(p, e - p).c_str())); p = e + 1; } }
    // results.tsv: one line per machine (latest), rewritten whole
    vector<string> res(ms.size()); vector<int> fin(ms.size(), 0);
    { string d; if (readf(dir + "/results.tsv", d)) { size_t p = 0; while (p < d.size()) { size_t e = d.find('\n', p); string l = d.substr(p, e - p); p = e + 1;
        for (size_t i = 0; i < ms.size(); i++) if (l.compare(0, ms[i].size() + 1, ms[i] + "\t") == 0) { res[i] = l; fin[i] = l.find("\tRUN\t") == string::npos; } } } }
    auto saveres = [&](const string &prog) {
        string o; for (auto &l : res) if (!l.empty()) o += l + "\n"; writef(dir + "/results.tsv", o);
        writef(dir + "/PROGRESS", prog + "\n");
        writef(dir + "/COMMIT", prog + "\n");
    };
    // optional 4th argument: file of machines (first column) that stop after the 1e12 tier (counters whose tape
    // grows logarithmically and so cannot turn into a translated cycler at these scales)
    vector<string> lowtier; if (argc > 4) { FILE *f = fopen(argv[4], "r"); char b[512]; while (f && fgets(b, sizeof b, f)) { char m[256]; if (sscanf(b, "%255s", m) == 1) lowtier.push_back(m); } if (f) fclose(f); }
    time_t lastck = time(0); long ckint = 180;
    for (size_t ti = 0; ti < tiers.size(); ti++) {
        u64 tgt = tiers[ti];
        for (size_t i = 0; i < ms.size(); i++) {
            if (fin[i]) continue;
            if (tgt > (u64)1e12 && find(lowtier.begin(), lowtier.end(), ms[i]) != lowtier.end()) continue;
            string sp = dir + "/m" + to_string(i) + ".bin", d; Sim s; s.name = ms[i];
            if (!parse(ms[i].c_str())) { res[i] = ms[i] + "\tparse error"; fin[i] = 1; continue; }
            if (readf(sp, d)) { if (!unpack(s, d)) { fprintf(stderr, "bad state %s\n", sp.c_str()); return 2; } setK(s.K); }
            else { int k = pickK(ms[i]); if (k < 0) k = -k; setK(k); s.K = k; }
            if (s.steps >= tgt) continue;
            time_t t0 = time(0);
            while (s.result == 0 && s.steps < tgt) {
                time_t nd = time(0) + 180; if (deadline && deadline < nd) nd = deadline;
                simulate(s, tgt, nd);
                if (s.result || s.steps >= tgt || stopflag || (deadline && time(0) >= deadline) || time(0) - lastck >= ckint) {
                    res[i] = line(s, (double)(time(0) - t0));
                    if (s.result) fin[i] = 1;
                    { string z = zpack(pack(s)); ckint = z.size() > (20u << 20) ? 1200 : 180; writef(sp, z); }
                    char pr[256]; snprintf(pr, sizeof pr, "tier %zu (%.0e) machine %zu/%zu at %.3e steps", ti, (double)tgt, i, ms.size(), (double)s.steps);
                    saveres(pr); lastck = time(0);
                    fprintf(stderr, "%s\n", res[i].c_str());
                }
                if (stopflag || (deadline && time(0) >= deadline)) return 10;
            }
        }
    }
    saveres("done all tiers");
    return 0;
}
