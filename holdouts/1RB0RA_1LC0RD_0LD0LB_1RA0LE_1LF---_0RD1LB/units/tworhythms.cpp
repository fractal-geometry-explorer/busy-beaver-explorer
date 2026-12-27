// Can groups of one or two units, one behind the other, send a rhythm that makes a group of three units halt?
//
// First all rhythms of at most LEN trips that make one of the threes halt are listed.  The table of threes.cpp (least
// number of trips until a halt) cuts the search.  Then the rhythm of the left end, 0 and 2 in turn, is sent through
// every group of one or two units, what comes out through every group again, and so on.  The groups are far from each
// other, so nothing but the rhythm goes from one to the next, and the phase of the first trip is free.  Behind every
// level one more group is searched completely, for all rhythms kept: a branch ends as soon as what it sends is not the
// beginning of a listed rhythm.
// All lengths are exact here.  A rhythm is written as the differences of the phases of one trip and the next.
//
// g++ -O2 -std=c++17 -fopenmp -o /tmp/tworhythms tworhythms.cpp
// /tmp/threes 3 12 0 any /tmp/dist.txt; /tmp/tworhythms /tmp/dist.txt LEN M GAPMAX LEVELS KEEP TRIPS
//   units with up to M pairs 01, gaps 12 to GAPMAX (threes: to 18); KEEP rhythms of TRIPS trips go to the next level
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

const char *TM[6] = {"1RB0RA", "1LC0RD", "0LD0LB", "1RA0LE", "1LF---", "0RD1LB"};
const int EDGE = 1000;                              // free cells on both sides of a group

struct Side { int b; vector<int> l; };              // the cell next to the head; the last run is next to the head
struct Conf { bool right; int s; Side L, R; };
struct Unit { int m; bool v; };                     // 111 (01)^m 00, or 0000 for v
struct Group { vector<Unit> u; vector<int> gap; };  // the gaps are the lengths between two cuts, free cells + 2

int bitOf(int p) { return 1 - (p & 1); }
int st(int p) { return "AABD"[p & 3] - 'A'; }
int lst(int b) { return b ? 2 : 1; }
int after(int b, int c) { return c & 1 ? b : 1 - b; }
int big(int x) { return x < 16 ? x : 12 + (x & 3); }

void pop(Side &s) {
    if (--s.l.back() == 0) s.l.pop_back();
    else s.b = 1 - s.b;
}
void push(Side &s, int first, int last, int c) {
    if (!s.l.empty() && first != s.b) s.l.back() += c;
    else s.l.push_back(c);
    s.b = last;
}
bool step(Conf &k) {                                // as in threes.cpp
    int b = k.right ? k.R.b : k.L.b, s = k.s;
    if (k.right && (s == 0 || (s == 1 && b) || (s == 3 && !b))) {
        int p = s == 0 ? 1 - b : s == 1 ? 2 : 3, x = k.R.l.back();
        k.R.l.pop_back();
        k.R.b = after(b, x);
        k.s = st(p + x);
        push(k.L, 1 - b, bitOf(p + x), x);
        return true;
    }
    if (!k.right && ((s == 2 && b) || (s == 1 && !b))) {
        int x = k.L.l.back(), n = b ^ (x & 1);
        k.L.l.pop_back();
        k.L.b = after(b, x);
        k.s = lst(n);
        push(k.R, 1 - b, n, x);
        return true;
    }
    const char *t = TM[s] + 3 * b;
    if (t[0] == '-') return false;
    int w = t[0] - '0';
    pop(k.right ? k.R : k.L);
    k.s = t[2] - 'A';
    k.right = t[1] == 'R';
    push(k.right ? k.L : k.R, w, w, 1);
    return true;
}

Side build(const Group &g) {
    vector<int> l = {EDGE};
    for (size_t i = 0; i < g.u.size(); i++) {
        if (i) l.push_back(g.gap[i - 1]);
        l.push_back(1);
        l.push_back(2 * g.u[i].m + 2);
        if (g.u[i].v) l.push_back(1), l.push_back(1);
    }
    l.push_back(EDGE);
    reverse(l.begin(), l.end());
    return {0, l};
}

// One trip that enters in phase q, until the head is back on the left; the phases of the trips that go on to the right
// are added to `out`.  False: the machine halts.
bool trip(Side &R, int q, vector<int> &out) {
    Conf c{true, st(q), {R.b, {}}, R};
    while (true) {
        if (c.right && c.R.l.empty()) {
            for (int p = 0; p < 4; p++)
                if (st(p) == c.s && bitOf(p) == c.L.b) { out.push_back(p); break; }
            c.right = false;
            c.s = lst(c.L.b);
            c.R.b = c.L.b;
        }
        if (!c.right && c.L.l.empty()) {
            R = c.R;
            return true;
        }
        if (!step(c)) return false;
    }
}
int first(const Side &R, int c) { return R.b ? 2 * c : 2 * c + 1; }

string show(const Group &g) {
    string s;
    for (size_t i = 0; i < g.u.size(); i++)
        s += (i ? " " + to_string(g.gap[i - 1]) + " " : "") + to_string(g.u[i].m) + (g.u[i].v ? "v" : "u");
    return s;
}

map<vector<int>, int> least;                        // the table of threes.cpp
int dist(const Side &R) {
    vector<int> k = {1 - (R.b ^ (1 - (R.l.back() & 1)))};
    for (int i = int(R.l.size()) - 2; i >= 1; i--) k.push_back(big(R.l[i]));
    auto it = least.find(k);
    return it == least.end() ? 1 << 20 : it->second;
}

struct Rhythm { string w; int from, group, q0; };
struct State { Side R; string sent; int last, q; bool any; };

bool feed(State &s, int q) {                        // one trip into a group that does not halt
    vector<int> o;
    if (!trip(s.R, q, o)) puts("a group of one or two units halts"), exit(1);
    s.q = q;
    for (int x : o) {
        if (s.any) s.sent += char('0' + ((x - s.last) & 3));
        s.last = x;
        s.any = true;
    }
    return !o.empty();
}

int main(int argc, char **argv) {
    if (argc < 8) return 1;
    int len = atoi(argv[2]), M = atoi(argv[3]), gmax = atoi(argv[4]), levels = atoi(argv[5]);
    size_t keep = atol(argv[6]);
    int trips = atoi(argv[7]);
    {
        ifstream f(argv[1]);
        string line;
        while (getline(f, line)) {
            istringstream q(line);
            int d, x;
            vector<int> k;
            q >> d;
            while (q >> x) k.push_back(x);
            least[k] = d;
        }
    }
    vector<Unit> units;
    for (int m = 0; m <= max(M, 7); m++) units.push_back({m, false}), units.push_back({m, true});
    vector<Group> groups, threes;
    for (auto a : units)
        for (auto b : units)
            for (auto c : units)
                for (int g = 12; g <= 18; g += 2)
                    for (int h = 12; h <= 18; h += 2) threes.push_back({{a, b, c}, {g, h}});
    units.resize(2 * (M + 1));
    for (auto a : units) {
        groups.push_back({{a}, {}});
        for (auto b : units)
            for (int g = 12; g <= gmax; g += 2) groups.push_back({{a, b}, {g}});
    }

    unordered_map<string, int> halting;
#pragma omp parallel for schedule(dynamic, 64)
    for (size_t i = 0; i < threes.size(); i++) {
        struct S { Side R; string w; int q; };
        vector<S> stack;
        set<string> mine;
        Side R0 = build(threes[i]);
        if (dist(R0) > len) continue;
        for (int c = 0; c < 2; c++) {
            S s{R0, "", first(R0, c)};
            vector<int> o;
            if (trip(s.R, s.q, o)) stack.push_back(s);
        }
        while (!stack.empty()) {
            S s = stack.back();
            stack.pop_back();
            if (dist(s.R) + int(s.w.size()) + 1 > len) continue;
            for (int c = 0; c < 2; c++) {
                S t{s.R, s.w + char('0' + 2 * c), (s.q + 2 * c) & 3};
                vector<int> o;
                if (trip(t.R, t.q, o)) stack.push_back(t);
                else mine.insert(t.w);
            }
        }
#pragma omp critical
        for (auto &w : mine) halting.emplace(w, i);
    }
    map<size_t, int> count;
    unordered_set<string> begins;
    for (auto &h : halting) {
        count[h.first.size() + 1]++;
        for (size_t i = 0; i <= h.first.size(); i++) begins.insert(h.first.substr(0, i));
    }
    printf("%zu threes, %zu rhythms that make one of them halt; by trips:", threes.size(), halting.size());
    for (auto &c : count) printf(" %zu: %d", c.first, c.second);
    printf("\n%zu groups of one or two units\n", groups.size());

    vector<Rhythm> all(2);
    vector<int> now = {0, 1};
    for (int i = 0; i + 1 < trips; i++) all[0].w += i % 2 ? '2' : '0', all[1].w += i % 2 ? '0' : '2';
    all[0].from = all[1].from = all[0].group = all[1].group = -1;
    long hits = 0;
    mt19937_64 rng(1);
    for (int level = 0;; level++) {
        sort(now.begin(), now.end(), [&](int a, int b) { return all[a].w < all[b].w; });
        // one more group, completely: `now` is sorted, so that common beginnings are run only once
        long visits = 0;
        size_t best = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : visits) reduction(max : best)
        for (size_t gi = 0; gi < groups.size(); gi++)
            for (int c = 0; c < 2; c++) {
                State s0{build(groups[gi]), "", 0, 0, false};
                int q0 = first(s0.R, c);
                feed(s0, q0);
                vector<State> st = {s0};
                string prev;
                size_t dead = 1 << 30;
                for (int f : now) {
                    const string &w = all[f].w;
                    size_t same = 0;
                    while (same < prev.size() && same < w.size() && prev[same] == w[same]) same++;
                    prev = w;
                    if (same >= dead) continue;
                    dead = 1 << 30;
                    st.resize(min(st.size(), same + 1));
                    while (st.size() <= w.size()) {
                        State s = st.back();
                        size_t old = s.sent.size();
                        feed(s, (s.q + w[st.size() - 1] - '0') & 3);
                        visits++;
                        bool stop = false;
                        for (size_t n = old + 1; n <= s.sent.size() && !stop; n++) {
                            string b = s.sent.substr(0, n);
                            if (!begins.count(b)) stop = true;
                            else best = max(best, n + 1);
                            auto it = halting.find(b);
                            if (it == halting.end()) continue;
                            stop = true;
#pragma omp critical
                            if (hits++ < 3) {
                                printf("HALT: %s [%s]", show(threes[it->second]).c_str(), b.c_str());
                                printf(" <- %s, first phase %d [%s]", show(groups[gi]).c_str(), q0, w.c_str());
                                for (int a = f; all[a].group >= 0; a = all[a].from)
                                    printf(" <- %s, first phase %d [%s]", show(groups[all[a].group]).c_str(), all[a].q0,
                                           all[all[a].from].w.c_str());
                                puts("");
                            }
                        }
                        if (stop) {
                            dead = st.size();
                            break;
                        }
                        st.push_back(s);
                    }
                }
            }
        printf("behind %d groups: %zu rhythms, all groups behind them: %ld visits, at most %zu trips as in a halting rhythm, "
               "halts %ld\n", level, now.size(), visits, best, hits);
        fflush(stdout);
        if (level == levels) break;
        // the next level, or a random part of it
        double part = min(1.0, 8.0 * keep / (2.0 * now.size() * groups.size()));
        unordered_map<string, Rhythm> next;
        long total = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : total)
        for (size_t gi = 0; gi < groups.size(); gi++) {
            mt19937_64 r(1000003 * (level + 1) + gi);
            vector<Rhythm> mine;
            for (int c = 0; c < 2; c++) {
                State s0{build(groups[gi]), "", 0, 0, false};
                int q0 = first(s0.R, c);
                feed(s0, q0);
                vector<State> st = {s0};
                string prev;
                for (int f : now) {
                    if (part < 1 && (r() >> 11) * 0x1p-53 > part) continue;
                    const string &w = all[f].w;
                    size_t same = 0;
                    while (same < prev.size() && same < w.size() && prev[same] == w[same]) same++;
                    prev = w;
                    st.resize(min(st.size(), same + 1));
                    while (st.size() <= w.size() && int(st.back().sent.size()) < trips) {
                        State s = st.back();
                        feed(s, (s.q + w[st.size() - 1] - '0') & 3);
                        st.push_back(s);
                    }
                    if (st.back().sent.size() >= 17) mine.push_back({st.back().sent.substr(0, trips), f, int(gi), q0});
                }
            }
            total += mine.size();
#pragma omp critical
            for (auto &x : mine) next.emplace(x.w, x);
        }
        vector<Rhythm> list;
        for (auto &x : next) list.push_back(x.second);
        sort(list.begin(), list.end(), [](const Rhythm &a, const Rhythm &b) { return a.w < b.w; });
        printf("level %d: %ld rhythms, %zu different\n", level + 1, total, list.size());
        shuffle(list.begin(), list.end(), rng);
        if (list.size() > keep) list.resize(keep);
        now.clear();
        for (auto &x : list) now.push_back(all.size()), all.push_back(x);
    }
}
