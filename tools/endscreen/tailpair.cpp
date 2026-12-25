// Do two runs of one table halt together because their tapes differ only at one end?
//
//   tailpair TABLE START START STEPS [CONTEXT...]
//
// Both runs start from blank tape, in the two START states (A..F). Whenever the head comes to an end of the tape (ends.h) in the same
// state, with at least 48 equal cells next to that end, the tapes are L a and L b (written from that end; L is the common part). The program then
// follows every visit the head can make from L into a and b, in every state that a move into them can enter. If both runs always come back in
// one state, the cells they have in common next to L beyond CONTEXT cells are given to L, and the new pair is followed in turn. When the list
// of pairs closes, the two runs halt together, whatever L is and whatever happens there. The Lean form of the argument is
// tools/lean/TM/MovingShield.lean.
//
// Prints one line per end; on success the steps at which the runs were compared, the context, and the pairs.
#include <algorithm>
#include <iostream>
#include <map>
#include <set>
#include "ends.h"
using std::pair; using std::string; using std::vector;

constexpr size_t MAXPAIRS = 1000, MAXVISITS = 500, MAXWIDTH = 6000, MAXTRIES = 120, MAXTAIL = 600;
constexpr long FUEL = 20000;

struct Arrival { int state; i64 off, step; string tape; };   // the tape read from the end

static vector<Arrival> arrivals(const Machine &M, int start, int e, i64 S) {
    Run r(M, start); vector<Arrival> out; i64 seen = 0;
    while (r.k < S && out.size() < MAXVISITS) {
        i64 c = r.h >> 3;
        if (c > (r.lo >> 3) + 4 && c < (r.hi >> 3) - 4) { r.run(r.k + 1); if (r.why == HALT || r.why == LOOP) break; continue; }
        if (!r.cell()) break;
        if (r.log[e].n == seen) continue;
        seen = r.log[e].n;
        string t = r.tape();
        if (t.size() > MAXWIDTH) break;
        if (e) std::reverse(t.begin(), t.end());
        out.push_back({r.s, e ? r.hi - r.h : r.h - r.lo, r.k, t});
    }
    return out;
}

// The table as seen from the end: moves are reversed when the tape is read from the right.
struct Table { int nx[12], wr[12], mv[12]; std::set<int> enter; };

// One visit to t (blank tape beyond it) in state s, from its first cell. false: halt, or no return within FUEL steps.
static bool visit(const Table &T, string &t, int &s) {
    i64 h = 0;
    for (long k = 0; k < FUEL; k++) {
        if (h == (i64)t.size()) t.append(64, '0');
        int i = 2 * s + (t[h] - '0');
        if (T.nx[i] < 0) return false;
        t[h] = '0' + T.wr[i]; h += T.mv[i]; s = T.nx[i];
        if (h < 0) return true;
    }
    return false;
}

static void strip(string &a, string &b, size_t context) {
    size_t n = std::max(a.size(), b.size()) + 1, q = 0;
    a.resize(n, '0'); b.resize(n, '0');
    while (q < n && a[q] == b[q]) q++;
    if (q > context) a.erase(0, q - context), b.erase(0, q - context);
    for (string *x : {&a, &b}) while (x->size() > 1 && x->back() == '0') x->pop_back();
}

static bool closes(const Table &T, string a, string b, size_t context, vector<pair<string, string>> &pairs) {
    strip(a, b, context);
    std::set<pair<string, string>> seen{{a, b}};
    pairs = {{a, b}};
    for (size_t i = 0; i < pairs.size(); i++) {
        for (int s0 : T.enter) {
            auto [x, y] = pairs[i]; int s = s0, t = s0;
            if (!visit(T, x, s) || !visit(T, y, t) || s != t) return false;
            strip(x, y, context);
            if (seen.insert({x, y}).second) pairs.push_back({x, y});
        }
        if (pairs.size() > MAXPAIRS) return false;
    }
    return true;
}

int main(int c, char **v) {
    if (c < 5) { fprintf(stderr, "usage: tailpair TABLE START START STEPS [CONTEXT...]\n"); return 2; }
    Machine M(v[1]);
    vector<size_t> contexts; for (int i = 5; i < c; i++) contexts.push_back(atoi(v[i]));
    if (contexts.empty()) contexts = {4, 5, 6, 8, 12, 16, 24};
    for (int e = 0; e < 2; e++) {
        Table T;
        for (int i = 0; i < 12; i++) {
            T.nx[i] = M.nx[i];
            if (M.nx[i] < 0) continue;
            T.wr[i] = M.wr[i]; T.mv[i] = e ? -M.mv[i] : M.mv[i];
            if (T.mv[i] == 1) T.enter.insert(T.nx[i]);
        }
        auto A = arrivals(M, v[2][0] - 'A', e, (i64)atof(v[4])), B = arrivals(M, v[3][0] - 'A', e, (i64)atof(v[4]));
        std::map<string, vector<size_t>> at;
        auto key = [](const Arrival &x) { return std::to_string(x.state) + "," + std::to_string(x.off) + "," + x.tape.substr(0, 48); };
        for (size_t j = 0; j < B.size(); j++) if (B[j].tape.size() > 48) at[key(B[j])].push_back(j);
        std::set<pair<string, string>> tried;
        [&] {
            for (auto &a : A) {
                if (a.tape.size() <= 48 || !at.count(key(a))) continue;
                for (size_t j : at[key(a)]) {
                    auto &b = B[j];
                    size_t q = 0; while (q < a.tape.size() && q < b.tape.size() && a.tape[q] == b.tape[q]) q++;
                    string x = a.tape.substr(q - 24), y = b.tape.substr(q - 24);
                    if (std::max(x.size(), y.size()) > MAXTAIL || tried.size() > MAXTRIES || !tried.insert({x, y}).second) continue;
                    vector<pair<string, string>> pairs;
                    for (size_t k : contexts) if (closes(T, x, y, k, pairs)) {
                        printf("%c HALT TOGETHER steps %lld %lld context %zu pairs %zu\n", "LR"[e], (long long)a.step, (long long)b.step, k, pairs.size());
                        for (auto &p : pairs) printf("  %s %s\n", p.first.c_str(), p.second.c_str());
                        return;
                    }
                }
            }
            printf("%c nothing found (%zu, %zu arrivals, %zu pairs of ends tried)\n", "LR"[e], A.size(), B.size(), tried.size());
        }();
    }
}
