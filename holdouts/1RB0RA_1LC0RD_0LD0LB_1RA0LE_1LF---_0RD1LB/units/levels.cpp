// Every rhythm that groups of one or two units, one behind the other, can send to the units behind them.
//
// The rhythm of the left end, 0 and 2 in turn, goes into any group of one or two ordinary units, what comes out goes
// into any second group, and so on.  Level n is the set of all rhythms behind at most n groups, as a finite automaton.
// It is complete: units of all lengths, and all gaps from 10 free cells on in a group.  The groups are far apart.
// A gap or a unit that is still open stands for c, c + 4, c + 8, ... with its least value c; the choice is made when c
// gets below 12.  So a gap does not forget how much it has grown (the forms of threes.cpp do, and allow too much).
// Lengths from CAP on may shrink again without a reason, so the sets can only be too large, never too small.
// After every level: can a rhythm of the set make three units halt?  If so, a shortest row is written down.
//
// g++ -O2 -std=c++17 -o /tmp/levels levels.cpp;  /tmp/levels RULE LEVELS
//   RULE = 1: every gap obeys the rule for neighbours (twelfth pass) at the start, also between two groups.
//   RULE = 2: besides, every gap inside a group is at least the smallest gap of its kind in the real run up to 10^14
//   steps, and kinds of neighbours that the real run never has are left out (table REAL, from realgaps_out.txt).
//   LEVELS = 3 takes 1 minute, 4 takes 8 minutes and 7 GB.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
typedef unsigned char u8;
typedef unsigned long long u64;

const char *TM[6] = {"1RB0RA", "1LC0RD", "0LD0LB", "1RA0LE", "1LF---", "0RD1LB"};
const int WIN = 12, CAP = 24, OPEN = 128;           // OPEN: the flag of a length that is still open
int RULE = 0;

struct Run { int c; bool big; };
struct Side { int b; vector<Run> l; };              // b: the cell next to the head; the last run is next to the head
struct Conf { bool right; int s; Side L, R; };

int bitOf(int p) { return 1 - (p & 1); }
int st(int p) { return "AABD"[p & 3] - 'A'; }
int lst(int b) { return b ? 2 : 1; }
int after(int b, int c) { return c & 1 ? b : 1 - b; }

void pop(Side &s) {
    Run &x = s.l.back();
    if (x.c == 1) {
        s.l.pop_back();
    } else {
        x.c--;
        s.b = 1 - s.b;
    }
}
void push(Side &s, int first, int last, Run r) {
    if (!s.l.empty() && first != s.b) {
        s.l.back().c += r.c;
        s.l.back().big |= r.big;
    } else {
        s.l.push_back(r);
    }
    s.b = last;
}

bool step(Conf &k) {                                // false: the machine halts
    int b = k.right ? k.R.b : k.L.b, s = k.s;
    if (k.right && (s == 0 || (s == 1 && b) || (s == 3 && !b))) {
        int p = s == 0 ? 1 - b : s == 1 ? 2 : 3;
        Run x = k.R.l.back();
        k.R.l.pop_back();
        k.R.b = after(b, x.c);
        k.s = st(p + x.c);
        push(k.L, 1 - b, bitOf(p + x.c), x);
        return true;
    }
    if (!k.right && ((s == 2 && b) || (s == 1 && !b))) {
        Run x = k.L.l.back();
        k.L.l.pop_back();
        int n = b ^ (x.c & 1);
        k.L.b = after(b, x.c);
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
    push(k.right ? k.L : k.R, w, w, {1, false});
    return true;
}


// ---- groups -------------------------------------------------------------------------------------------------------

// What goes from one group to the next: '0' and '2' (difference to the phase of the trip before), and for the first
// trip a letter from 'A' on: its phase, and the kind of the last unit of the group (for the rule).
const char EDGE = 'I';                              // first trip from the left end: no rule
enum Kind { SHORT, ENDS2, SHORT4, ENDS4 };          // 11100, longer unit ending in 100, 1110000, longer ending in 0000

struct Edge { int to; string out; bool halts; };
struct Form { int bit, last, sent; string d; };     // sent: last phase sent on, or 8 + shift + 4 * kind before the first

int len(char c) { return u8(c) & 127; }
bool isOpen(char c) { return u8(c) & OPEN; }

struct Unit { int m; bool v; };                     // 111 (01)^m 00, or 0000 for v
string cuts(const vector<Unit> &u, const vector<int> &gap) {
    string d;
    auto add = [&](int c) { d += char(c >= 12 ? c | OPEN : c); };
    for (size_t i = 0; i < u.size(); i++) {
        if (i) add(gap[i - 1]);
        add(1);
        add(2 * u[i].m + 2);
        if (u[i].v) add(1), add(1);
    }
    return d;
}
// the rule for neighbours: free cells mod 4 between a unit of kind a and the unit b
// The smallest gap in the real run, by kind (realgaps_out.txt, column real): zeros and min(cells of the middle, 2) of the
// left unit, the same with min(.., 4) of the right unit, free cells mod 4, smallest number of free cells; -1: never.
const int REAL[][6] = {
    {2, 0, 2, 0, 2, 10}, {2, 0, 2, 2, 0, -1}, {2, 0, 2, 2, 2, 10}, {2, 0, 2, 4, 0, 4}, {2, 0, 2, 4, 2, -1},
    {2, 0, 4, 0, 2, 6}, {2, 0, 4, 2, 0, 20}, {2, 0, 4, 4, 0, 0}, {2, 2, 2, 0, 0, -1}, {2, 2, 2, 0, 2, 10},
    {2, 2, 2, 2, 0, 4}, {2, 2, 2, 2, 2, 10}, {2, 2, 2, 4, 0, 4}, {2, 2, 2, 4, 2, 20}, {2, 2, 4, 0, 0, 0},
    {2, 2, 4, 0, 2, 6}, {2, 2, 4, 2, 0, 4}, {2, 2, 4, 4, 0, 0}, {4, 0, 2, 0, 0, 12}, {4, 0, 2, 0, 2, -1},
    {4, 0, 2, 2, 0, 4}, {4, 0, 2, 2, 2, 18}, {4, 0, 2, 4, 0, 20}, {4, 0, 2, 4, 2, 2}, {4, 0, 4, 0, 0, 8},
    {4, 0, 4, 0, 2, 10}, {4, 0, 4, 2, 2, 20}, {4, 0, 4, 4, 2, 2}, {4, 2, 2, 0, 0, 12}, {4, 2, 2, 0, 2, -1},
    {4, 2, 2, 2, 0, 4}, {4, 2, 2, 2, 2, -1}, {4, 2, 2, 4, 0, -1}, {4, 2, 2, 4, 2, 2}, {4, 2, 4, 0, 0, 8},
    {4, 2, 4, 0, 2, -1}, {4, 2, 4, 2, 2, -1}, {4, 2, 4, 4, 2, 2}};
int smallest(Kind a, Unit b, int f) {               // -1: never
    int lz = a >= SHORT4 ? 4 : 2, lm = a == ENDS2 || a == ENDS4 ? 2 : 0, rz = b.v ? 4 : 2, rm = min(2 * b.m, 4);
    for (auto &r : REAL)
        if (r[0] == lz && r[1] == lm && r[2] == rz && r[3] == rm && r[4] == (f & 3)) return r[5];
    return -1;
}
bool rule(Kind a, Unit b, int freeCells) {
    if (!RULE) return true;
    if (RULE == 2 && smallest(a, b, freeCells) < 0) return false;
    int f = freeCells & 3;
    bool four = a >= SHORT4;
    if (b.m == 0 && !b.v) return f == (four ? 0 : 2);
    if ((b.m == 0 && b.v) || (b.m == 1 && !b.v)) return a != SHORT || f == 2;
    return f == (four ? 2 : 0);
}
Kind kind(Unit a) { return a.v ? (a.m ? ENDS4 : SHORT4) : a.m ? ENDS2 : SHORT; }

struct Groups {
    bool sends;                                     // false: what the group sends does not matter (the last group)
    vector<Form> form;
    vector<Unit> firstUnit;                         // of the starts
    vector<int> starts;
    unordered_map<string, int> id;
    vector<vector<Edge>> next[2];
    vector<char> known[2];

    int node(int bit, int last, int sent, const string &d) {
        string k = {char(bit), char(last), char(sent)};
        auto r = id.emplace(k + d, form.size());
        if (r.second) {
            form.push_back({bit, last, sent, d});
            for (int x = 0; x < 2; x++) next[x].emplace_back(), known[x].push_back(0);
        }
        return r.first->second;
    }
    Groups(int nmin, int nmax, bool sends_) : sends(sends_) {
        vector<Unit> all;
        for (int m = 0; m < 7; m++) all.push_back({m, false}), all.push_back({m, true});
        vector<pair<vector<Unit>, vector<int>>> rows;
        for (auto a : all) rows.push_back({{a}, {}});
        for (int n = 1; n <= nmax; n++) {
            vector<pair<vector<Unit>, vector<int>>> more;
            for (auto &r : rows) {
                if (n >= nmin)
                    for (int l = 1; l < 4; l += 2) {
                        starts.push_back(node(0, l, sends ? 8 + 4 * kind(r.first.back()) : 0, cuts(r.first, r.second)));
                        firstUnit.push_back(r.first[0]);
                    }
                for (auto b : all)
                    for (int g = 12; g < 16; g += 2) {
                        Kind a = kind(r.first.back());
                        if (!rule(a, b, g - 2)) continue;
                        int h = g;                  // with RULE 2 the least gap of its class that the real run has
                        while (RULE == 2 && h - 2 < smallest(a, b, g - 2)) h += 4;
                        more.push_back(r);
                        more.back().first.push_back(b);
                        more.back().second.push_back(h);
                    }
            }
            rows.swap(more);
        }
    }
    // may the first trip, marked with the letter c, come into start number i?
    bool fits(char c, int i) const {
        if (c == EDGE) return true;
        int k = c - 'A', l = form[starts[i]].last, gap = (l - (2 * (k & 1) + (l & 1))) & 3;
        return rule(Kind(k >> 1), firstUnit[i], gap - 2);
    }
    // everything that one trip with the letter 2 x can do to a form
    const vector<Edge> &trip(int u, int x) {
        if (known[x][u]) return next[x][u];
        known[x][u] = 1;
        Form f = form[u];
        int q = (f.last + 2 * x) & 3;
        vector<Edge> res;
        auto send = [&](int &sent, string &o, int p) {
            if (!sends) return;
            if (sent < 8) o += char('0' + ((p - sent) & 3));
            else o += char('A' + 2 * ((sent - 8) >> 2) + (((p - sent) & 3) >> 1));
            sent = p;
        };
        if (f.d.empty()) {                          // nothing is left of the group
            string o;
            int sent = f.sent;
            send(sent, o, q);
            res.push_back({node(f.bit, q, sent, ""), o, false});
            return next[x][u] = res;
        }
        struct State { bool right; int bit, near, sent; string d, out; };
        deque<State> todo = {{false, f.bit, q, f.sent, f.d, ""}};
        while (!todo.empty()) {
            State s = todo.front();
            todo.pop_front();
            Side win{s.bit, {{WIN, false}}}, body{1 - s.bit, {{WIN, false}}};
            for (size_t i = s.d.size(); i-- > 0;) body.l.push_back({len(s.d[i]), isOpen(s.d[i])});
            Conf c{!s.right, s.right ? lst(s.bit) : st(q), s.right ? body : win, s.right ? win : body};
            bool ok = true;
            while (ok && !(c.right ? c.R : c.L).l.empty()) ok = step(c);
            if (!ok) {
                res.push_back({-1, s.out, true});
                continue;
            }
            const Side &t = c.right ? c.L : c.R;
            int left = c.right ? t.l.front().c : t.l.back().c, right = c.right ? t.l.back().c : t.l.front().c;
            int sent = s.sent, p = -1;
            string o = s.out;
            if (c.right) {
                for (int z = 0; z < 4; z++)
                    if (st(z) == c.s && bitOf(z) == t.b) p = z;
                send(sent, o, p);
            }
            if (t.l.size() == 1) {
                int l = c.right ? p : (s.near + t.l[0].c) & 3;
                res.push_back({node(bitOf(l), l, sent, ""), o, false});
                continue;
            }
            if (sends) sent = sent >= 8 ? 8 + (((sent - 8) & ~3) | ((sent + WIN - right) & 3)) : (sent + WIN - right) & 3;
            int bit = 1 - (t.b ^ (1 - (t.l.back().c & 1))), near = (s.near + left - WIN) & 3;
            vector<string> out = {""};
            for (size_t i = t.l.size() - 2; i >= 1; i--) {
                vector<int> v;
                int y = t.l[i].c;
                bool open = t.l[i].big || y >= CAP;
                if (open)
                    for (; y < 12; y += 4) v.push_back(y);
                while (y >= CAP + 4) y -= 4;
                v.push_back(open ? y | OPEN : y);
                vector<string> o2;
                for (auto &a : out)
                    for (int z : v) o2.push_back(a + char(z));
                out.swap(o2);
            }
            for (auto &d : out)
                if (c.right) todo.push_back({true, bit, near, sent, d, o});
                else res.push_back({node(bit, near, sent, d), o, false});
        }
        return next[x][u] = res;
    }
    string show(int u) const {
        string s;
        for (char c : form[u].d) s += (s.empty() ? "" : " ") + to_string(len(c)) + (isOpen(c) ? "+" : "");
        return s;
    }
};

// ---- automata -----------------------------------------------------------------------------------------------------

const int SYM = 11;                                 // '0', '2', 'A' ... 'I'
int sym(char c) { return c >= 'A' ? 2 + c - 'A' : c == '2'; }
char letter(int x) { return x >= 2 ? char('A' + x - 2) : x ? '2' : '0'; }
struct Dfa { vector<array<int, SYM>> t; };          // state 0: before the first trip; all states accept
array<int, SYM> none() {
    array<int, SYM> r;
    r.fill(-1);
    return r;
}

Dfa minimize(const Dfa &a) {
    size_t n = a.t.size(), k = 1;
    vector<int> c(n, 0);
    while (true) {
        map<array<int, SYM + 1>, int> ids;
        vector<int> d(n);
        for (size_t i = 0; i < n; i++) {
            array<int, SYM + 1> s;
            s[SYM] = c[i];
            for (int x = 0; x < SYM; x++) s[x] = a.t[i][x] < 0 ? -1 : c[a.t[i][x]];
            d[i] = ids.emplace(s, ids.size()).first->second;
        }
        c.swap(d);
        if (ids.size() == k) break;
        k = ids.size();
    }
    Dfa b;                                          // state 0 was seen first, so it is 0 again
    b.t.assign(k, none());
    for (size_t i = 0; i < n; i++)
        for (int x = 0; x < SYM; x++)
            if (a.t[i][x] >= 0) b.t[c[i]][x] = c[a.t[i][x]];
    return b;
}

typedef vector<pair<char, int>> Arrows;
Dfa determinize(const vector<Arrows> &nfa, const vector<int> &start) {
    size_t n = nfa.size(), k = 1;                   // first merge states with the same future
    vector<int> c(n, 0);
    while (true) {
        unordered_map<string, int> ids;
        vector<int> d(n);
        for (size_t i = 0; i < n; i++) {
            set<pair<char, int>> s;
            for (auto &e : nfa[i]) s.insert({e.first, c[e.second]});
            string z(reinterpret_cast<const char *>(&c[i]), 4);
            for (auto &e : s) z += e.first, z.append(reinterpret_cast<const char *>(&e.second), 4);
            d[i] = ids.emplace(z, ids.size()).first->second;
        }
        c.swap(d);
        if (ids.size() == k) break;
        k = ids.size();
    }
    vector<Arrows> e(k);
    vector<char> done(k, 0);
    for (size_t i = 0; i < n; i++) {
        if (done[c[i]]) continue;
        done[c[i]] = 1;
        set<pair<char, int>> s;
        for (auto &x : nfa[i]) s.insert({x.first, c[x.second]});
        e[c[i]].assign(s.begin(), s.end());
    }
    map<vector<int>, int> id;
    vector<vector<int>> sets;
    Dfa a;
    auto node = [&](const set<int> &s) {
        vector<int> v(s.begin(), s.end());
        auto r = id.emplace(v, sets.size());
        if (r.second) sets.push_back(v), a.t.push_back(none());
        return r.first->second;
    };
    set<int> s0;
    for (int s : start) s0.insert(c[s]);
    node(s0);
    for (size_t i = 0; i < sets.size(); i++) {
        set<int> to[SYM];
        for (int s : sets[i])
            for (auto &x : e[s]) to[int(x.first)].insert(x.second);
        for (int x = 0; x < SYM; x++)
            if (!to[x].empty()) {
                int v = node(to[x]);
                a.t[i][x] = v;
            }
    }
    return minimize(a);
}

// all rhythms of `a`, and all that a group sends when it gets one of them
Dfa behind(const Dfa &a, Groups &g) {
    vector<Arrows> e;
    vector<vector<int>> quiet;                      // moves without a letter
    vector<tuple<int, int, string>> state;
    unordered_map<string, int> id;
    vector<int> start;
    auto node = [&](int s, int u, const string &wait) {
        string k(reinterpret_cast<const char *>(&s), 4);
        k.append(reinterpret_cast<const char *>(&u), 4);
        auto r = id.emplace(k + wait, state.size());
        if (r.second) state.push_back({s, u, wait}), e.emplace_back(), quiet.emplace_back();
        return r.first->second;
    };
    auto feed = [&](int from, int s, int u, int x) {
        for (Edge o : g.trip(u, x)) {
            if (o.halts) puts("a group of one or two units halts"), exit(1);
            int v = node(s, o.to, o.out);
            if (from < 0) start.push_back(v);
            else quiet[from].push_back(v);
        }
    };
    for (int x = 2; x < SYM; x++)
        if (a.t[0][x] >= 0)
            for (size_t i = 0; i < g.starts.size(); i++)
                if (g.fits(letter(x), i)) feed(-1, a.t[0][x], g.starts[i], 0);
    for (size_t i = 0; i < state.size(); i++) {
        auto [s, u, wait] = state[i];
        if (!wait.empty()) {
            int v = node(s, u, wait.substr(1));
            e[i].push_back({char(sym(wait[0])), v});
            continue;
        }
        for (int x = 0; x < 2; x++)
            if (a.t[s][x] >= 0) feed(i, a.t[s][x], u, x);
    }
    size_t n = e.size();
    vector<Arrows> e2(n);
    vector<size_t> mark(n, n);
    for (size_t i = 0; i < n; i++) {
        vector<int> todo = {int(i)};
        mark[i] = i;
        while (!todo.empty()) {
            int v = todo.back();
            todo.pop_back();
            e2[i].insert(e2[i].end(), e[v].begin(), e[v].end());
            for (int w : quiet[v])
                if (mark[w] != i) mark[w] = i, todo.push_back(w);
        }
    }
    for (auto &r : a.t) {                           // a group may be missing
        e2.emplace_back();
        for (int x = 0; x < SYM; x++)
            if (r[x] >= 0) e2.back().push_back({char(x), int(n) + r[x]});
    }
    start.push_back(n);
    return determinize(e2, start);
}

size_t words(const Dfa &a, int k) {                 // different words of k letters after the first trip
    set<pair<int, unsigned>> now;
    for (size_t i = 1; i < a.t.size(); i++) now.insert({i, 0});
    for (int j = 0; j < k; j++) {
        set<pair<int, unsigned>> next;
        for (auto &p : now)
            for (int x = 0; x < 2; x++)
                if (a.t[p.first][x] >= 0) next.insert({a.t[p.first][x], 2 * p.second + x});
        now.swap(next);
    }
    set<unsigned> w;
    for (auto &p : now) w.insert(p.second);
    return w.size();
}

// ---- three units --------------------------------------------------------------------------------------------------

// breadth first over automaton and form; the shortest rhythm that halts, or "" if there is none
string threes(const Dfa &a, Groups &g) {
    vector<u64> state;
    vector<unsigned> from;
    vector<char> by;
    vector<unsigned> table(1 << 20, 0);
    auto slot = [&](u64 z) {
        size_t i = (z * 0x9E3779B97F4A7C15ull >> 20) & (table.size() - 1);
        while (table[i] && state[table[i] - 1] != z) i = (i + 1) & (table.size() - 1);
        return i;
    };
    auto add = [&](u64 z, unsigned p, char x) {
        size_t i = slot(z);
        if (table[i]) return;
        state.push_back(z);
        from.push_back(p);
        by.push_back(x);
        table[i] = state.size();
        if (state.size() * 3 > table.size() * 2) {
            table.assign(table.size() * 2, 0);
            for (size_t j = 0; j < state.size(); j++) table[slot(state[j])] = j + 1;
        }
    };
    string word;
    auto back = [&](size_t i, char x) {
        word = string(1, x);
        for (; ; i = from[i]) {
            word += by[i];
            if (from[i] == ~0u) break;
        }
        reverse(word.begin(), word.end());
    };
    for (int x = 2; x < SYM; x++)
        if (a.t[0][x] >= 0)
            for (size_t i = 0; i < g.starts.size(); i++)
                if (g.fits(letter(x), i))
                    for (auto &e : g.trip(g.starts[i], 0)) add(u64(a.t[0][x]) << 32 | e.to, ~0u, letter(x));
    for (size_t i = 0; i < state.size() && word.empty(); i++) {
        int s = state[i] >> 32, u = state[i] & 0xffffffff;
        for (int x = 0; x < 2 && word.empty(); x++) {
            if (a.t[s][x] < 0) continue;
            for (auto &e : g.trip(u, x)) {
                if (e.halts) {
                    back(i, letter(x));
                    break;
                }
                add(u64(a.t[s][x]) << 32 | e.to, i, letter(x));
            }
        }
    }
    printf("  three units behind them: %zu states, %s\n", state.size(), word.empty() ? "none halts" : ("a halt after " + to_string(word.size()) + " trips").c_str());
    fflush(stdout);
    return word;
}

// a group that sends `word` when it gets a rhythm of `a`; for the last group (halts = true): that halts at its end
string group(const Dfa &a, Groups &g, const string &word, bool halts, string &name) {
    struct Node { int s, u, pos, from, start; char by; };
    vector<Node> all;
    set<array<int, 4>> seen;
    int hit = -1;
    auto feed = [&](int from, int s, int u, int x, char by, int start, int pos) {
        for (Edge e : g.trip(u, x)) {
            int p = pos + int(halts);
            if (halts && (by != word[pos] || e.halts != (p == int(word.size())))) continue;
            bool ok = true;
            if (!halts)
                for (char c : e.out) {
                    if (p < int(word.size()) && word[p] != c) ok = false;
                    p = min(p + 1, int(word.size()));
                }
            if (!ok) continue;
            if (!e.halts && !seen.insert({s, e.to, p, start}).second) continue;
            all.push_back({s, e.to, p, from, start, by});
            if (p == int(word.size()) && hit < 0) hit = all.size() - 1;
        }
    };
    for (int x = 2; x < SYM; x++)
        if (a.t[0][x] >= 0)
            for (size_t i = 0; i < g.starts.size(); i++)
                if (g.fits(letter(x), i)) feed(-1, a.t[0][x], g.starts[i], 0, letter(x), i, 0);
    for (size_t i = 0; i < all.size() && hit < 0; i++) {
        Node n = all[i];
        for (int x = 0; x < 2 && hit < 0; x++)
            if (a.t[n.s][x] >= 0) feed(i, a.t[n.s][x], n.u, x, letter(x), n.start, n.pos);
    }
    if (hit < 0) puts("no group found"), exit(1);
    name = g.show(g.starts[all[hit].start]);
    string w;
    for (int i = hit; i >= 0; i = all[i].from) w += all[i].by;
    reverse(w.begin(), w.end());
    return w;
}

int main(int argc, char **argv) {
    if (argc < 3) return 1;
    RULE = atoi(argv[1]);
    int levels = atoi(argv[2]);
    Groups g(1, 2, true), three(3, 3, false);
    Dfa edge;
    edge.t.assign(4, none());
    edge.t[0][sym(EDGE)] = 1;                       // then 0 2 0 2 ... or 2 0 2 0 ...
    edge.t[1][0] = edge.t[3][0] = 2;
    edge.t[1][1] = edge.t[2][1] = 3;
    vector<Dfa> level = {minimize(edge)};
    for (int n = 1; n <= levels; n++) {
        level.push_back(behind(level.back(), g));
        const Dfa &a = level.back();
        printf("behind at most %d groups: automaton with %zu states; words of 4, 6, 8, 10, 12 letters:", n, a.t.size());
        for (int k = 4; k <= 12; k += 2) printf(" %zu", words(a, k));
        puts("");
        fflush(stdout);
        string w = threes(a, three), name;
        if (w.empty()) continue;
        group(a, three, w, true, name);
        printf("  the row, from right to left (lengths from cut to cut, + stands for more by a multiple of 4):\n");
        printf("  %s <- %s\n", name.c_str(), w.c_str());
        for (int k = n - 1; k >= 0; k--) {
            w = group(level[k], g, w, false, name);
            printf("  %s <- %s\n", name.c_str(), w.c_str());
        }
        break;
    }
}
