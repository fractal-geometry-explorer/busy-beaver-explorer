/* 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC epoch by epoch: the exact epoch map of py/rebuild.py (function epoch)
 * in C++ with GMP. From the tape `0 1 0 W` (head in C on the first 0) to the next such tape, without running it.
 *
 *   1. left to right: the stream at every run start (memoised by stream and run length);
 *   2. the last run and blank tape are run on their stream until the head comes back in A (m arrivals);
 *   3. right to left: block i waits after its e-th sending-on, which used e' arrivals from block i-1 (big integers);
 *   4. the left end holds the m-th string with no two 0s in a row, then 1; the return of the head is run directly.
 *
 * Same words as py/rebuild.py at every epoch compared (to epoch 42).
 * usage: epoch TARGET [DIR]
 *   DIR (default $LR_CKPT, else .) holds state.txt (epoch number, then the runs) and results.txt (one line per
 *   epoch); both are replaced atomically after every epoch that took over 20 s and at the end. Resumes from state.txt.
 *   Stops before $LR_DEADLINE if the next epoch would not fit. Exit 0: target reached or a halt; 10: time is up.
 * build: g++ -O2 -o epoch epoch.cpp -lgmp */
#include <gmp.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
#include <unistd.h>
using namespace std;
typedef vector<unsigned char> Cells;
enum { A, B, C, D, E, F };
static const char *M = "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC";
static int W[6][2], DD[6][2], T[6][2];
static void die(const char *s) { printf("ERROR %s\n", s); fflush(stdout); exit(3); }

/* run a block entered at its left or right end; side 0 = leaves left, 1 = leaves right */
static void run_block(Cells &t, bool fromLeft, int &st, int &side) {
    long pos = fromLeft ? 0 : (long)t.size() - 1, n = t.size();
    for (long k = 0; k < 100000000L; k++) {
        if (pos < 0) { side = 0; return; }
        if (pos >= n) { side = 1; return; }
        int x = t[pos];
        if (T[st][x] < 0) die("a block halts inside the word");
        t[pos] = W[st][x]; pos += DD[st][x]; st = T[st][x];
    }
    die("block does not hand the head back");
}

struct Stream { string u, v; bool operator<(const Stream &o) const { return tie(u, v) < tie(o.u, o.v); } };
static Stream canon(string u, string v) {
    for (size_t p = 1; p <= v.size(); p++) if (v.size() % p == 0) {
        bool ok = true;
        for (size_t i = p; i < v.size() && ok; i++) ok = v[i] == v[i - p];
        if (ok) { v = v.substr(0, p); break; }
    }
    while (!u.empty() && u.back() == v.back()) { u.pop_back(); v = v.back() + v.substr(0, v.size() - 1); }
    return {u, v};
}
struct Block {                    /* a run length under a stream */
    vector<Cells> cells;          /* cells while waiting after each sending-on */
    vector<unsigned long> used;   /* arrivals used by then */
    unsigned long j, per_in;      /* start of the period in the lists; arrivals per period */
    int out;                      /* stream id sent on */
};
static vector<Stream> streams;
static map<Stream, int> sid;
static map<pair<int, int>, Block *> memo;
static int intern(const Stream &s) {
    auto it = sid.find(s);
    if (it != sid.end()) return it->second;
    streams.push_back(s);
    return sid[s] = streams.size() - 1;
}
static Block *block(int s, int r) {
    auto key = make_pair(s, r);
    auto it = memo.find(key);
    if (it != memo.end()) return it->second;
    string u = streams[s].u, v = streams[s].v, out;
    Block *b = new Block;
    Cells t(r + 1, 1);
    t[r] = 0;
    map<tuple<unsigned long, Cells, bool>, pair<unsigned long, unsigned long>> seen;
    unsigned long i = 0;
    bool idle = true;
    for (;;) {
        unsigned long place = i < u.size() ? i : u.size() + (i - u.size()) % v.size();
        auto k = make_tuple(place, t, idle);
        auto f = seen.find(k);
        if (f != seen.end()) {
            b->j = f->second.first;
            b->per_in = i - f->second.second;
            if (b->j == out.size()) die("a block falls silent");
            b->out = intern(canon(out.substr(0, b->j), out.substr(b->j)));
            break;
        }
        seen[k] = make_pair((unsigned long)out.size(), i);
        int st, side;
        if (idle) { st = (i < u.size() ? u[i] : v[(i - u.size()) % v.size()]) - 'A'; i++; run_block(t, true, st, side); }
        else { st = C; run_block(t, false, st, side); }
        if (side == 1) { out += char('A' + st); b->cells.push_back(t); b->used.push_back(i); idle = false; }
        else if (st == C) idle = true;
        else die("a block leaves the protocol");
    }
    return memo[key] = b;
}

/* the m-th string that starts with 1 and has no two 0s in a row (m >= 1; shortest first, then dictionary order) */
static void fib_string(const mpz_t m0, vector<unsigned char> &d) {
    mpz_t m, a1, a0;
    mpz_init_set(m, m0); mpz_init_set_ui(a1, 1); mpz_init_set_ui(a0, 1);
    long k = 1;
    while (mpz_cmp(m, a1) > 0) { mpz_sub(m, m, a1); mpz_add(a0, a0, a1); mpz_swap(a0, a1); k++; }
    d.assign(1, 1);
    for (long q = 1; q < k; q++) {
        mpz_sub(a1, a1, a0); mpz_swap(a0, a1);      /* for one digit fewer */
        if (d.back() == 1 && mpz_cmp(m, a0) <= 0) d.push_back(0);
        else { if (d.back() == 1) mpz_sub(m, m, a0); d.push_back(1); }
    }
    mpz_clear(m); mpz_clear(a1); mpz_clear(a0);
}

/* one epoch: runs is replaced by the next word. Returns the visits, or "HALT". */
static string epoch(vector<int> &runs, double &sweep) {
    size_t n = runs.size();
    if (runs[0] < 3) die("the first run is 1 (not covered)");
    vector<Block *> bl(n - 1);
    int s = intern(Stream{"", "D"});
    for (size_t i = 0; i + 1 < n; i++) { bl[i] = block(s, runs[i]); s = bl[i]->out; }
    string u = streams[s].u, v = streams[s].v, visits;
    Cells top(runs[n - 1], 1);
    unsigned long m = 0;
    for (;;) {
        int st = (m < u.size() ? u[m] : v[(m - u.size()) % v.size()]) - 'A';
        m++;
        size_t n0 = top.size();
        top.resize(n0 + 12, 0);
        long pos = 0;
        while (pos >= 0) {
            if (pos >= (long)top.size()) die("top window too small");
            int x = top[pos];
            if (T[st][x] < 0) return "HALT";
            top[pos] = W[st][x]; pos += DD[st][x]; st = T[st][x];
        }
        while (!top.empty() && top.back() == 0) top.pop_back();
        if (top.size() > n0) visits += st == A ? 'B' : 'D';
        if (st == A) break;
        if (st != C) die("the top leaves the protocol");
        if (m > 100000) die("the top does not come to an end");
    }
    mpz_t e;
    mpz_init_set_ui(e, m);
    vector<const Cells *> wait(n - 1);
    for (size_t i = n - 1; i-- > 0;) {
        Block *b = bl[i];
        size_t len = b->cells.size();
        if (mpz_cmp_ui(e, len) <= 0) {
            size_t k = mpz_get_ui(e) - 1;
            wait[i] = &b->cells[k];
            mpz_set_ui(e, b->used[k]);
        } else {
            mpz_sub_ui(e, e, 1 + b->j);
            unsigned long rem = mpz_tdiv_q_ui(e, e, len - b->j);
            wait[i] = &b->cells[b->j + rem];
            mpz_mul_ui(e, e, b->per_in);
            mpz_add_ui(e, e, b->used[b->j + rem]);
        }
    }
    vector<unsigned char> dig;
    fib_string(e, dig);
    mpz_clear(e);
    dig.push_back(1);
    const long PAD = 1 << 16;
    Cells t(PAD, 0);
    for (auto d : dig) { t.push_back(d); t.push_back(d); }
    for (auto *c : wait) t.insert(t.end(), c->begin(), c->end());
    long pos = (long)t.size() - 1, first = PAD;
    t.insert(t.end(), top.begin(), top.end());
    t.resize(t.size() + 64, 0);
    int st = A;
    sweep = 0;
    for (unsigned long k = 0;; k++) {
        if (st == C && pos < first && t[pos] == 0 && t[pos + 1] == 1 && t[pos + 2] == 0) { sweep = k; break; }
        int x = t[pos];
        if (T[st][x] < 0) return "HALT";
        if (W[st][x] && pos < first) first = pos;
        t[pos] = W[st][x]; pos += DD[st][x]; st = T[st][x];
        if (pos < 1 || pos + 3 >= (long)t.size()) die("the return sweep leaves the window");
    }
    long hi = t.size();
    while (t[hi - 1] == 0) hi--;
    runs.clear();
    int r = 0;
    for (long i = pos + 3; i < hi; i++) { if (t[i]) r++; else { runs.push_back(r); r = 0; } }
    runs.push_back(r);
    return visits;
}

static void put(const string &dir, const char *name, const string &text) {
    string p = dir + "/" + name, q = p + ".tmp";
    FILE *f = fopen(q.c_str(), "w");
    if (!f || fwrite(text.data(), 1, text.size(), f) != text.size()) die("cannot write the state");
    fflush(f); fsync(fileno(f)); fclose(f);
    if (rename(q.c_str(), p.c_str())) die("cannot rename the state");
}
static double now() { struct timespec t; clock_gettime(CLOCK_REALTIME, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

int main(int c, char **v) {
    for (int s = 0; s < 6; s++) for (int x = 0; x < 2; x++) {
        const char *p = M + s * 7 + x * 3;
        if (p[0] == '-') { T[s][x] = -1; continue; }
        W[s][x] = p[0] - '0'; DD[s][x] = p[1] == 'R' ? 1 : -1; T[s][x] = p[2] - 'A';
    }
    if (c < 2) { fprintf(stderr, "usage: epoch TARGET [DIR]\n"); return 2; }
    int target = atoi(v[1]), ep = 0;
    string dir = c > 2 ? v[2] : getenv("LR_CKPT") ? getenv("LR_CKPT") : ".", lines;
    double deadline = getenv("LR_DEADLINE") ? atof(getenv("LR_DEADLINE")) : 1e18, last = 0;
    vector<int> w(1, 8);
    if (FILE *f = fopen((dir + "/state.txt").c_str(), "r")) {
        double sec;
        if (fscanf(f, "epoch %d seconds %lf", &ep, &sec) != 2) die("bad state");
        last = sec;
        w.clear();
        int r;
        while (fscanf(f, "%d", &r) == 1) w.push_back(r);
        fclose(f);
        if (FILE *g = fopen((dir + "/results.txt").c_str(), "r")) {
            char buf[4096]; size_t k;
            while ((k = fread(buf, 1, sizeof buf, g)) > 0) lines.append(buf, k);
            fclose(g);
        }
    }
    auto save = [&]() {
        string s = "epoch " + to_string(ep) + " seconds " + to_string(last) + "\n";
        for (int r : w) { s += to_string(r); s += ' '; }
        put(dir, "state.txt", s + "\n");
        put(dir, "results.txt", lines);
    };
    while (ep < target) {
        double t0 = now(), sweep = 0;
        if (t0 + 2.5 * last + 120 > deadline) { save(); printf("time is up at epoch %d\n", ep); return 10; }
        string vis = epoch(w, sweep);
        ep++;
        last = now() - t0;
        if (vis == "HALT") {
            lines += to_string(ep) + " HALT\n"; put(dir, "results.txt", lines); printf("%d HALT\n", ep); return 0;
        }
        long cells = 0, one = -1;
        int mx = 0;
        for (size_t i = 0; i < w.size(); i++) { cells += w[i] + 1; if (w[i] == 1) one = i; if (w[i] > mx) mx = w[i]; }
        int s = intern(Stream{"", "D"});
        for (size_t i = 0; i + 1 < w.size(); i++) s = block(s, w[i])->out;
        char buf[400];
        string top = streams[s].u + "(" + streams[s].v + ")";
        if (top.size() > 40) top = top.substr(0, 40) + "...";
        snprintf(buf, sizeof buf, "%d %s runs %zu cells %ld last_run %d last_one_to_top %ld max_run %d top_stream %s "
                 "sweep_steps %.3g streams %zu seconds %.1f\n", ep, vis.c_str(), w.size(), cells, w.back(),
                 one < 0 ? -1 : (long)w.size() - 1 - one, mx, top.c_str(), sweep, streams.size(), last);
        lines += buf;
        fputs(buf, stdout); fflush(stdout);
        if (last > 20) save();
    }
    save();
    return 0;
}
