// The two end screens. One JSON line per result; see README.md.
//
//   endscreen repeat MACHINE STEPS
//       for each end: does the tape next to it repeat from visit to visit?
//   endscreen shadow STEPS SEEDS TABLE STATE...
//       runs of one TABLE from blank tape, one per start STATE (A..F), and SEEDS * 2 control runs of the same table from unrelated tapes;
//       for each pair of runs and each end: do they make the same visits?
//   endscreen log MACHINE STEPS END [slow]
//       the visits themselves (test); slow: cell by cell
#include <algorithm>
#include <map>
#include <memory>
#include <random>
#include <unordered_map>
#include "ends.h"
using std::string; using std::vector;

struct Lag { i64 p = 0, held = 0; double soft = 0; i64 softp = 0; };

// The best period of the end of the sequence: x[i] = x[i-p] for the last `held` places, as many as possible (smallest p on a tie).
// soft: the largest share of agreeing places among the last 4096 for one lag up to 1024, which allows slips.
static Lag period(const vector<u64> &x) {
    Lag r; i64 n = x.size();
    if (n < 2) return r;
    vector<i64> z(n, 0);                             // Z function of the reversed sequence
    auto at = [&](i64 i) { return x[n - 1 - i]; };
    for (i64 i = 1, l = 0, e = 0; i < n; i++) {
        if (i < e) z[i] = std::min(e - i, z[i - l]);
        while (i + z[i] < n && at(z[i]) == at(i + z[i])) z[i]++;
        if (i + z[i] > e) l = i, e = i + z[i];
        if (z[i] > r.held) r.held = z[i], r.p = i;
    }
    i64 L = std::min<i64>(4096, n / 2);
    for (i64 p = 1; p <= std::min<i64>(1024, n - L); p++) {
        i64 c = 0;
        for (i64 i = n - L; i < n; i++) c += x[i] == x[i - p];
        if (double(c) / L > r.soft + 1e-9) r.soft = double(c) / L, r.softp = p;
    }
    return r;
}

static u64 key(const Visit &v, int w) { return v.h[w] ? Run::mix(v.h[w] + v.state) | 1 : 0; }

static void repeat(const char *m, i64 S) {
    Machine M(m); Run R(M);
    R.run(S);
    printf("{\"screen\":\"repeat\",\"machine\":\"%s\",\"steps\":%lld,\"stop\":\"%s\",\"width\":%lld,\"ends\":[", m, (long long)R.k,
           why_name(R.why), (long long)(R.hi - R.lo + 1));
    for (int e = 0; e < 2; e++) {
        auto v = R.log[e].tail(); i64 n = v.size();
        printf("%s{\"end\":\"%c\",\"visits\":%lld,\"last\":%lld,\"moved\":%lld,\"windows\":[", e ? "," : "", "LR"[e], (long long)R.log[e].n,
               (long long)(n ? v.back().step : 0), (long long)(e ? R.hi - CELLS / 2 : CELLS / 2 - R.lo));
        bool first = true;
        for (int w = 0; w < NWIN; w++) {
            i64 a = n; while (a > 0 && v[a - 1].h[w]) a--;       // visits with this window hashed
            if (n - a < 32) continue;
            vector<u64> x; for (i64 i = a; i < n; i++) x.push_back(key(v[i], w));
            Lag g = period(x);
            printf("%s{\"cells\":%d,\"logged\":%lld", first ? "" : ",", 16 << w, (long long)(n - a)); first = false;
            if (g.held >= std::max<i64>(3 * g.p, 32)) {
                i64 b = n - g.held - g.p, deep = 0;              // first visit of the repeating stretch
                vector<u64> d(x.end() - g.p, x.end()); std::sort(d.begin(), d.end());
                for (i64 i = n - g.p; i < n; i++) deep += v[i].depth >= 16 << w;
                printf(",\"period\":%lld,\"held\":%lld,\"since\":%lld,\"grew\":%lld,\"distinct\":%lld,\"deep\":%lld", (long long)g.p,
                       (long long)g.held, (long long)v[b].step, (long long)(v.back().end - v[b].end),
                       (long long)(std::unique(d.begin(), d.end()) - d.begin()), (long long)deep);
            }
            printf(",\"soft\":%.4f,\"softlag\":%lld}", g.soft, (long long)g.softp);
        }
        printf("]}");
    }
    puts("]}");
}

// ---- shadowing ----

constexpr int KEYS[] = {-1, 0, 2, 4, 6, 8};   // -1: trip depth cut at 200; else the window 16 << w with the state
constexpr int NKEYS = sizeof KEYS / sizeof *KEYS;

static vector<u64> seq(const Log &g, int w) {
    vector<u64> x;
    for (auto &v : g.head) x.push_back(w < 0 ? std::min<i64>(v.depth, 200) + 1 : key(v, w));
    return x;
}

struct Match { double all = 0, late = 0; i64 shift = 0, overlap = 0, run = 0; };

// Best shift of b against a. Candidates: shifts voted for by 6-grams that occur at most 8 times in b, and small shifts.
static Match align(const vector<u64> &a, const vector<u64> &b) {
    Match best; i64 na = a.size(), nb = b.size(); constexpr int G = 6;
    if (na < 64 || nb < 64) return best;
    auto gram = [&](const vector<u64> &x, i64 i) { u64 h = 7; for (int j = 0; j < G; j++) h = Run::mix(h ^ x[i + j]); return h; };
    std::unordered_map<u64, vector<i64>> at;
    for (i64 i = 0; i + G <= nb; i++) { auto &l = at[gram(b, i)]; if (l.size() < 9) l.push_back(i); }
    std::unordered_map<i64, i64> votes;
    for (i64 i = 0; i + G <= na; i++) {
        auto it = at.find(gram(a, i));
        if (it != at.end() && it->second.size() < 9) for (i64 j : it->second) votes[i - j]++;
    }
    vector<std::pair<i64, i64>> c;
    for (auto &p : votes) c.push_back({-p.second, p.first});
    size_t keep = std::min<size_t>(c.size(), 64);
    std::partial_sort(c.begin(), c.begin() + keep, c.end()); c.resize(keep);
    for (i64 d = -64; d <= 64; d++) c.push_back({0, d});
    for (auto &p : c) {
        i64 d = p.second, lo = std::max<i64>(0, d), hi = std::min(na, nb + d), n = hi - lo;   // a[i] against b[i-d]
        if (n < 64 || n * 4 < std::min(na, nb)) continue;
        i64 all = 0, late = 0, r = 0, run = 0, m = 0;
        for (i64 i = lo; i < hi; i++) {
            if (!a[i] || !b[i - d]) continue;
            bool q = a[i] == b[i - d]; m++;
            all += q; late += q && i >= (lo + hi) / 2;
            r = q ? r + 1 : 0; run = std::max(run, r);
        }
        if (m < n / 2) continue;
        Match x; x.all = double(all) / n; x.late = double(late) / (hi - (lo + hi) / 2); x.shift = d; x.overlap = n; x.run = run;
        if (x.late > best.late) best = x;
    }
    return best;
}

static void shadow(i64 S, int seeds, const char *table, const vector<int> &starts) {
    Machine M(table);
    struct R { string name; bool control; Log log[2]; int why; i64 steps; };
    vector<R> runs;
    auto add = [&](const string &name, bool control, Run &r) {
        r.run(S);
        runs.push_back({name, control, {}, r.why, r.k});
        for (int e = 0; e < 2; e++) runs.back().log[e] = std::move(r.log[e]);
    };
    for (int s : starts) { Run r(M, s); add(string(1, 'A' + s), false, r); }
    std::mt19937_64 rng(20261225);
    for (int c = 0; c < seeds; c++) {                  // random words of 64 cells
        for (int tries = 0; tries < 20; tries++) {
            string t; for (int i = 0; i < 64; i++) t += '0' + (rng() >> 40 & 1);
            int s = rng() % 6;
            { Run p(M, s, t, 32); p.run(std::min<i64>(S, 10000000)); if (p.why != STEPS) continue; }
            Run r(M, s, t, 32); add("random" + std::to_string(c), true, r); break;
        }
    }
    for (int c = 0; c < seeds; c++) {                  // a tape of a member's own run, the two halves of its inside swapped
        for (int tries = 0; tries < 20; tries++) {
            int from = starts[(c + tries) % starts.size()];
            Run o(M, from); o.run(std::min<i64>(S / 100, 1000000) + rng() % 100000);
            string t = o.tape(); i64 n = t.size();
            if (o.why != STEPS || n < 60) continue;
            string in = t.substr(20, n - 40); i64 cut = in.size() / 4 + rng() % (in.size() / 2);
            t = t.substr(0, 20) + in.substr(cut) + in.substr(0, cut) + t.substr(n - 20);
            { Run p(M, o.s, t, o.h - o.lo); p.run(std::min<i64>(S, 10000000)); if (p.why != STEPS) continue; }
            Run r(M, o.s, t, o.h - o.lo); add("swapped" + std::to_string(c), true, r); break;
        }
    }
    printf("{\"screen\":\"shadow\",\"table\":\"%s\",\"steps\":%lld,\"runs\":[", table, (long long)S);
    for (size_t i = 0; i < runs.size(); i++) printf("%s{\"name\":\"%s\",\"stop\":\"%s\",\"steps\":%lld,\"visits\":[%lld,%lld]}", i ? "," : "",
        runs[i].name.c_str(), why_name(runs[i].why), (long long)runs[i].steps, (long long)runs[i].log[0].n, (long long)runs[i].log[1].n);
    printf("],\"pairs\":[");
    bool first = true;
    size_t N = starts.size();
    for (int e = 0; e < 2; e++) for (int q = 0; q < NKEYS; q++) {
        vector<vector<u64>> x; vector<double> self;
        for (auto &r : runs) x.push_back(seq(r.log[e], KEYS[q]));
        for (size_t i = 0; i < N; i++) self.push_back(period(x[i]).soft);
        // the controls are compared with every member; a member pair is judged against the better of its two members' best controls
        vector<double> ctl(N, 0); vector<string> who(N);
        for (size_t i = 0; i < N; i++) for (size_t j = N; j < runs.size(); j++) {
            double l = align(x[i], x[j]).late;
            if (l > ctl[i]) ctl[i] = l, who[i] = runs[j].name;
        }
        for (size_t i = 0; i < N; i++) for (size_t j = i + 1; j < N; j++) {
            Match m = align(x[i], x[j]);
            if (m.overlap < 64) continue;
            size_t c = ctl[i] > ctl[j] ? i : j;
            printf("%s{\"a\":\"%s\",\"b\":\"%s\",\"end\":\"%c\",\"cells\":%d,\"late\":%.4f,\"all\":%.4f,\"shift\":%lld,\"overlap\":%lld,\"run\":%lld,"
                   "\"self\":%.4f,\"control\":%.4f,\"control_run\":\"%s\"}", first ? "" : ",", runs[i].name.c_str(), runs[j].name.c_str(), "LR"[e],
                   KEYS[q] < 0 ? 0 : 16 << KEYS[q], m.late, m.all, (long long)m.shift, (long long)m.overlap, (long long)m.run,
                   std::max(self[i], self[j]), ctl[c], who[c].c_str());
            first = false;
        }
    }
    puts("]}");
}

int main(int c, char **v) {
    string mode = c > 1 ? v[1] : "";
    if (mode == "repeat" && c == 4) repeat(v[2], (i64)atof(v[3]));
    else if (mode == "shadow" && c > 5) {
        vector<int> s; for (int i = 5; i < c; i++) s.push_back(v[i][0] - 'A');
        shadow((i64)atof(v[2]), atoi(v[3]), v[4], s);
    } else if (mode == "log" && c >= 5) {
        Machine M(v[2]); Run R(M); R.run((i64)atof(v[3]), c == 5);
        for (auto &x : R.log[v[4][0] == 'R'].head) {
            printf("%lld %lld %lld %c", (long long)x.step, (long long)x.end, (long long)x.depth, 'A' + x.state);
            for (u64 h : x.h) printf(" %llx", (unsigned long long)h);
            puts("");
        }
        printf("%s %lld %lld\n", why_name(R.why), (long long)R.k, (long long)(R.hi - R.lo + 1));
    } else { fprintf(stderr, "usage: see the top of endscreen.cpp\n"); return 2; }
}
