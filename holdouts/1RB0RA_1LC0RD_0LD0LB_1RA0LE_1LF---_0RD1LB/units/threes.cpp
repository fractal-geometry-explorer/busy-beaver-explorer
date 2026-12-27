// Every form that a group of n units can take, for all rhythms of the trips that come in, or for the rhythms of a set.
//
// The forms are those of grouplean.py: the tape is cut where two equal cells meet, and a group is the list of lengths
// between the cuts.  A length of BIG or more is only known mod 4.  The units start with at least BIG - 2 free cells
// between them.  With an automaton (closedset.py ... L) the phases of the trips from the left must have its rhythm; the
// first trip may have any phase.  The row behind the group may be anything that sends the head back.
//
// g++ -O2 -std=c++17 -o /tmp/threes threes.cpp
// /tmp/threes N BIG [SHOTS [AUTOMATON|any [DISTANCES]]]
//   SHOTS = 1: the one-shot units 111 and 000 too.  DISTANCES: writes, for every form with the head on its left that can
//   still halt, the least number of trips from the left until then (input of tworhythms.cpp).
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef unsigned char u8;
typedef string Key;                                 // side and bit, state of the automaton, last phase, lengths

const char *TM[6] = {"1RB0RA", "1LC0RD", "0LD0LB", "1RA0LE", "1LF---", "0RD1LB"};
const int WIN = 12;
int BIG = 12;

struct Run { int c; bool big; };
struct Side { int b; vector<Run> l; };              // b: the cell next to the head; the last run is next to the head
struct Conf { bool right; int s; Side L, R; };
struct UsedUp {};                                   // a long run was used up: BIG is too small

int bitOf(int p) { return 1 - (p & 1); }
int st(int p) { return "AABD"[p & 3] - 'A'; }
int lst(int b) { return b ? 2 : 1; }
int after(int b, int c) { return c & 1 ? b : 1 - b; }
int nrm(int c) { return c < BIG + 4 ? c : BIG + (c & 3); }

void pop(Side &s) {
    Run &x = s.l.back();
    if (x.c == 1) {
        if (x.big) throw UsedUp();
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

Key key(bool right, int g, int a, int last, const string &d) {
    Key k;
    k += char(right | g << 1);
    k += char(a & 255);
    k += char(a >> 8);
    k += char(last);
    return k + d;
}
const size_t HEAD = 4;

string show(const Key &k) {
    string s = string(k[0] & 1 ? "head right" : "head left") + (k[0] & 2 ? ", bit 1:" : ", bit 0:");
    for (size_t i = HEAD; i < k.size(); i++) s += " " + to_string(int(k[i]));
    return s;
}

int main(int argc, char **argv) {
    if (argc < 3) return 1;
    int n = atoi(argv[1]);
    BIG = atoi(argv[2]);
    bool shots = argc > 3 && atoi(argv[3]), set_ = argc > 4 && string(argv[4]) != "any";
    vector<vector<int>> nxt;
    if (set_) {
        ifstream f(argv[4]);
        string line;
        getline(f, line);
        while (getline(f, line)) {
            istringstream q(line);
            vector<int> r(4);
            for (int &x : r) q >> x;
            nxt.push_back(r);
        }
        nxt.push_back({0, -1, 0, -1});              // before the first trip
    }

    typedef pair<int, string> Piece;                // bit in front, lengths
    auto cut = [](const string &w) {
        Piece r;
        int last = -1;
        for (int i = 0; i + 1 < int(w.size()); i++)
            if (w[i] == w[i + 1]) {
                if (last < 0) r.first = 1 - (w[i] - '0');
                else r.second += char(nrm(i - last));
                last = i;
            }
        return r;
    };
    set<Piece> units;
    for (int m = 0; m <= BIG; m++)
        for (string z : {"00", "0000"}) {
            string w = "111";
            for (int i = 0; i < m; i++) w += "01";
            units.insert(cut(w + z));
        }
    if (shots) units.insert(cut("111")), units.insert(cut("000"));
    vector<Piece> rows(units.begin(), units.end());
    for (int i = 1; i < n; i++) {
        vector<Piece> more;
        for (auto &x : rows) {
            int b = 1 - x.first;
            for (u8 d : x.second) b = after(b, d);
            for (auto &y : units)
                for (int g = BIG; g < BIG + 4; g++)
                    if ((g & 1 ? b : 1 - b) == 1 - y.first) more.push_back({x.first, x.second + char(g) + y.second});
        }
        rows.swap(more);
    }

    unordered_map<Key, Key> from;
    unordered_map<Key, vector<Key>> before;
    deque<Key> todo;
    bool dist = argc > 5;
    auto add = [&](const Key &k, const Key &p) {
        if (from.emplace(k, p).second) todo.push_back(k);
        if (dist && !p.empty()) before[k].push_back(p);
    };
    for (auto &x : rows)
        for (int l = 0; l < (set_ ? 4 : 1); l++)
            if (!set_ || bitOf(l) == x.first) add(key(false, x.first, set_ ? int(nxt.size()) - 1 : 0, l, x.second), "");
    size_t start = from.size();
    long usedup = 0;
    int moves = 0, near = 99, far = 99;
    vector<Key> halting;
    while (!todo.empty()) {
        Key k = todo.front();
        todo.pop_front();
        bool right = k[0] & 1;
        int g = k[0] >> 1 & 1, a = u8(k[1]) + 256 * u8(k[2]), last = k[3];
        bool halts = false;
        for (int q = 0; q < (right ? 1 : 4); q++) {
            int a2 = a;
            if (!right) {
                if (bitOf(q) != g) continue;
                if (set_ && (a2 = nxt[a][(q - last) & 3]) < 0) continue;
            }
            Conf c;
            c.right = !right;
            Side win{g, {{WIN, false}}}, body{1 - g, {{WIN, false}}};
            for (size_t i = k.size(); i-- > HEAD;) body.l.push_back({k[i], k[i] >= BIG});
            c.L = right ? body : win;
            c.R = right ? win : body;
            c.s = right ? lst(g) : st(q);
            int m = 0;
            bool ok = true;
            try {
                while (ok && !(c.right ? c.R : c.L).l.empty()) ok = step(c), m++;
            } catch (UsedUp &) {
                usedup++;
                continue;
            }
            if (!ok) {
                halts = true;
                continue;
            }
            moves = max(moves, m);
            const Side &s = c.right ? c.L : c.R;
            if (s.l.size() == 1) continue;          // the group is gone
            near = min(near, s.l.back().c);
            far = min(far, s.l.front().c);
            int left = c.right ? s.l.front().c : s.l.back().c;
            int last2 = set_ ? ((right ? last : q) + left - WIN) & 3 : 0;
            int g2 = 1 - (s.b ^ (1 - (s.l.back().c & 1)));
            vector<string> out = {""};
            for (size_t i = s.l.size() - 2; i >= 1; i--) {
                set<int> d;
                for (int t = 0; t < (s.l[i].big ? 4 : 1); t++) d.insert(nrm(s.l[i].c + 4 * t));
                vector<string> o2;
                for (auto &o : out)
                    for (int x : d) o2.push_back(o + char(x));
                out.swap(o2);
            }
            for (auto &o : out) add(key(c.right, g2, a2, last2, o), k);
        }
        if (halts) halting.push_back(k);
    }
    long left = 0;
    for (auto &x : from) left += !(x.first[0] & 1);
    printf("%d units%s, lengths known below %d, %s: %zu states to begin with, %zu in all (%ld with the head on the left), "
           "%zu halt, long runs used up %ld; at most %d moves for one visit, free cells near >= %d, far >= %d\n",
           n, shots ? " or one-shot units" : "", BIG, set_ ? "rhythms of the set" : "any rhythm", start, from.size(), left,
           halting.size(), usedup, moves, near, far);
    if (dist) {
        unordered_map<Key, int> d;
        deque<Key> todo2;
        for (auto &k : halting) d[k] = !(k[0] & 1), todo2.push_back(k);
        while (!todo2.empty()) {                    // the right side costs nothing, so it goes to the front
            Key k = todo2.front();
            todo2.pop_front();
            int x = d[k];
            for (auto &p : before[k]) {
                int y = x + !(p[0] & 1);
                auto it = d.find(p);
                if (it != d.end() && it->second <= y) continue;
                d[p] = y;
                if (y == x) todo2.push_front(p);
                else todo2.push_back(p);
            }
        }
        ofstream f(argv[5]);
        long can = 0;
        int least = 1 << 30;
        for (auto &x : d)
            if (!(x.first[0] & 1)) {
                can++;
                f << x.second << " " << (x.first[0] >> 1 & 1);
                for (size_t i = HEAD; i < x.first.size(); i++) f << " " << int(x.first[i]);
                f << "\n";
            }
        for (auto &x : rows) least = min(least, d.count(key(false, x.first, 0, 0, x.second)) ? d[key(false, x.first, 0, 0, x.second)] : least);
        printf("%ld of the forms with the head on the left can halt; from the start it takes at least %d trips\n", can, least);
    }
}
