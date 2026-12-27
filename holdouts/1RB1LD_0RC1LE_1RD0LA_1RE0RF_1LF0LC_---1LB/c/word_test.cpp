// Tests the tapes accepted by a finite automaton, one pass each: does the next start at the left end give a tape of the automaton again?
// A tape is read from its first 1, where the head stands in state F, to the right; the automaton also reads the blank rest.
//
//   word_test det < NFA > DFA          minimal automaton. NFA: "states start end", then lines "from to label" (label 0, 1, or 2 for no cell)
//   word_test run DFA SEC SEED MAX     for a third of SEC all short tapes by length, then random ones. Prints at most MAX lines
//                                      "TAPE HALT" and "TAPE NEXT" (NEXT is not accepted), the shortest first; counts on stderr
//
// g++ -O2 -std=c++17 -o word_test word_test.cpp
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

const char *MACHINE = "1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB";
struct Hash {
    size_t operator()(const vector<int> &v) const {
        size_t h = 1469598103934665603ull;
        for (int x : v) h = (h ^ x) * 1099511628211ull;
        return h ^ (h >> 29);
    }
};

int det() {
    int n, start, end, a, b, l;
    if (scanf("%d %d %d", &n, &start, &end) != 3) return 1;
    vector<array<vector<int>, 3>> E(n);
    while (scanf("%d %d %d", &a, &b, &l) == 3) E[a][l].push_back(b);
    vector<int> mark(n, 0);
    int tick = 0;
    auto closure = [&](vector<int> &s) {
        tick++;
        vector<int> o;
        for (int x : s) if (mark[x] != tick) mark[x] = tick, o.push_back(x);
        for (size_t i = 0; i < o.size(); i++)
            for (int y : E[o[i]][2]) if (mark[y] != tick) mark[y] = tick, o.push_back(y);
        sort(o.begin(), o.end());
        s = o;
    };
    unordered_map<vector<int>, int, Hash> id;
    vector<const vector<int> *> S;
    vector<array<int, 2>> T;
    vector<int> acc;
    auto number = [&](vector<int> v) {
        closure(v);
        auto r = id.emplace(v, (int)S.size());
        if (r.second) S.push_back(&r.first->first), acc.push_back(binary_search(v.begin(), v.end(), end));
        return r.first->second;
    };
    number({start});
    for (size_t i = 0; i < S.size(); i++) {
        array<int, 2> t;
        for (int c = 0; c < 2; c++) {
            vector<int> w;
            for (int x : *S[i]) w.insert(w.end(), E[x][c].begin(), E[x][c].end());
            t[c] = number(w);
        }
        T.push_back(t);
    }
    // merge states: refine the classes until their number stays the same
    size_t m = S.size(), k = 0;
    vector<int> cls = acc;
    while (true) {
        unordered_map<vector<int>, int, Hash> M;
        vector<int> d(m);
        for (size_t i = 0; i < m; i++) d[i] = M.emplace(vector<int>{cls[i], cls[T[i][0]], cls[T[i][1]]}, (int)M.size()).first->second;
        cls = d;
        if (M.size() == k) break;
        k = M.size();
    }
    vector<int> rep(k, -1), order(k, -1), todo{cls[0]};
    for (size_t i = 0; i < m; i++) if (rep[cls[i]] < 0) rep[cls[i]] = i;
    order[cls[0]] = 0;
    for (size_t i = 0; i < todo.size(); i++)
        for (int c = 0; c < 2; c++) {
            int d = cls[T[rep[todo[i]]][c]];
            if (order[d] < 0) order[d] = todo.size(), todo.push_back(d);
        }
    printf("%zu\n", todo.size());
    for (int x : todo) printf("%d %d %d\n", order[cls[T[rep[x]][0]]], order[cls[T[rep[x]][1]]], acc[rep[x]]);
    return 0;
}

const int LEN = 1 << 16;
unsigned char tape[LEN];
int W[6][2], D[6][2], N[6][2];
vector<array<int, 2>> d;
vector<char> acc;

// 0: next start is accepted, 1: it is not (written to next), 2: halt, 3: cut off
int pass(const string &w, string &next) {
    int lo = LEN / 2, p = lo, hi = lo + w.size(), q = 5, low = lo, left = lo, res = 3;  // left: no 1 on the tape before it
    for (size_t i = 0; i < w.size(); i++) tape[lo + i] = w[i] - '0';
    for (long s = 0; s < 2000000; s++) {
        int b = tape[p];
        if (N[q][b] < 0) { res = 2; break; }
        if (q == 5 && s) {
            while (left < p && !tape[left]) left++;
            if (left >= p) {
                int x = 0;
                next.clear();
                for (int i = p; i <= hi; i++) x = d[x][tape[i]], next += char('0' + tape[i]);
                res = !acc[x];
                break;
            }
        }
        tape[p] = W[q][b];
        p += D[q][b];
        q = N[q][b];
        left = min(left, p), low = min(low, p), hi = max(hi, p);
        if (p < 9 || p > LEN - 9) break;
    }
    memset(tape + low, 0, hi - low + 1);
    return res;
}

int run(const char *file, double sec, int seed, size_t most) {
    for (int q = 0; q < 6; q++)
        for (int b = 0; b < 2; b++) {
            const char *t = MACHINE + 7 * q + 3 * b;
            N[q][b] = t[0] == '-' ? -1 : t[2] - 'A', W[q][b] = t[0] == '1', D[q][b] = t[1] == 'R' ? 1 : -1;
        }
    ifstream f(file);
    int n;
    f >> n;
    d.resize(n), acc.resize(n);
    for (int i = 0, x; i < n; i++) f >> d[i][0] >> d[i][1] >> x, acc[i] = x;
    // dist: cells to an accepted tape that ends in 1 (or to acceptance); one[s]: a 1 can still come and be accepted
    vector<int> dist(n, 1 << 29);
    vector<char> one(n, 0);
    for (int i = 0; i < n; i++) if (acc[i]) dist[i] = 0;
    for (bool more = true; more;) {
        more = false;
        for (int i = 0; i < n; i++) {
            for (int b = 0; b < 2; b++) if (dist[d[i][b]] + 1 < dist[i]) dist[i] = dist[d[i][b]] + 1, more = true;
            if (!one[i] && (dist[d[i][1]] < 1 << 29 || one[d[i][0]])) one[i] = more = true;
        }
    }
    auto ok = [&](int s, int b) { return b ? dist[d[s][1]] < 1 << 29 : (bool)one[d[s][0]]; };
    typedef pair<size_t, string> Key;
    map<Key, string> out, halts;
    long count = 0, lead_out = 0, halted = 0, cut = 0;
    auto t0 = chrono::steady_clock::now();
    auto time = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    auto test = [&](const string &w) {
        string next;
        int r = pass(w, next);
        count++;
        if (r == 3) cut++;
        if (r != 1 && r != 2) return;
        next.erase(next.find_last_not_of('0') + 1);
        auto &m = r == 1 ? out : halts;
        (r == 1 ? lead_out : halted)++;
        m[{w.size(), w}] = next;
        if (m.size() > most) m.erase(prev(m.end()));
    };
    deque<pair<int, string>> todo{{0, ""}};
    for (long i = 0; !todo.empty() && ((i & 255) || time() < sec / 3); i++) {
        auto [s, w] = todo.front();
        todo.pop_front();
        if (acc[s] && !w.empty() && w.back() == '1') test(w);
        if (todo.size() < 4000000)
            for (int b = 0; b < 2; b++) if (ok(s, b)) todo.push_back({d[s][b], w + char('0' + b)});
    }
    long brief = count;
    mt19937 g(seed);
    for (long i = 0; (i & 255) || time() < sec; i++) {
        size_t len = 20 + g() % (g() % 4 ? 100 : 600);
        string w;
        int s = 0;
        while (w.size() < 2500 && !(acc[s] && w.size() >= len && w.back() == '1')) {
            int b = g() & 1, a0 = dist[d[s][0]], a1 = dist[d[s][1]];
            if (w.size() >= len && a0 != a1) b = a1 < a0;
            if (!ok(s, b)) b ^= 1;
            if (!ok(s, b)) break;
            w += char('0' + b), s = d[s][b];
        }
        if (acc[s] && !w.empty() && w.back() == '1') test(w);
    }
    fprintf(stderr, "%ld tapes (%ld short), %ld lead out, %ld halt, %ld cut off\n", count, brief, lead_out, halted, cut);
    for (auto &x : halts) printf("%s HALT\n", x.first.second.c_str());
    for (auto &x : out) printf("%s %s\n", x.first.second.c_str(), x.second.c_str());
    return 0;
}

int main(int c, char **v) {
    if (c == 2 && string(v[1]) == "det") return det();
    if (c == 6 && string(v[1]) == "run") return run(v[2], atof(v[3]), atoi(v[4]), atoi(v[5]));
    fprintf(stderr, "word_test det < NFA > DFA   or   word_test run DFA SEC SEED MAX\n");
    return 1;
}
