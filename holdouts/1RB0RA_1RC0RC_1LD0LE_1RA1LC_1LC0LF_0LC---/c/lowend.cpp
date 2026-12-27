// The low end of the round words: which forms can the part of a word below a height H take, round after round?
//
// Cut a round word at the last place where its path (V up, K or Q down) is at height H; the word ends at height 0.  The
// part in front of the cut acts on the low end only through four things: the D-units x and the C-calls n that arrive at
// the cut, the mode of the first token, and the cells of the cut that do not make up a token yet.  If nothing were lost
// or rounded in front of the cut, then x would be 2^H, and n (doubled if the first token answers B) would be
// 2^(H+1+3g), where g is the number of gains in front of the cut.  Here x may be off by at most X either way and n may
// be short by at most N 2^(3g), a new choice in every round.  Starting from all falls of H tokens K or Q, all forms are
// listed that can follow, for every g up to G.  If the list closes, then no word whose upper part keeps to these bounds
// and gains at most G times ever breaks down in its low end.  The bounds themselves are an assumption.
//
// build: g++ -O2 -std=c++17 -o lowend lowend.cpp
// usage: ./lowend H X N G [list]     exit code 1 if some round breaks down
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;

static int H;
static set<string> seen;
static deque<string> todo;

static void add(const string &w) {
    if (seen.insert(w).second) todo.push_back(w);
}

static void all_falls(const string &w, int missing) {
    if (!missing) { add(w); return; }
    all_falls("K" + w, missing - 1);
    all_falls("Q" + w, missing - 1);
}

// keep the part of w behind the last place at height H; if w is too low, any fall can stand in front
static void add_low_end(const string &w) {
    int h = 0;
    for (size_t i = w.size(); i--;) {
        h += w[i] == 'V' ? -1 : 1;
        if (h == H) { add(w.substr(i)); return; }
    }
    all_falls(w, H - h);
}

static void breaks(const char *what, const string &u, ll x, ll value, int g) {
    printf("BREAKS DOWN: %s in %s, x = %lld, n = %lld, %d gains in front\n", what, u.c_str(), x, value, g);
    exit(1);
}

// Cells left over at the cut and the mode of the next token, as they occur inside a word, and how far the path of the
// new word falls behind the cut if no call is lost: H + 3g + drop.
struct Cut { vector<int> cells; bool b; int drop; };
static const Cut cuts[] = {{{0}, false, 2}, {{1}, false, 2}, {{1}, true, -1}, {{1, 1, 0}, false, 0}};

static void round_of(const string &u, ll x, int g, int N) {
    ll x0 = x;
    string t;                                        // the tokens after the D-units, with the part of K^inf they reach
    for (size_t i = 0; i < u.size() || x; i++) {
        char c = i < u.size() ? u[i] : 'K';
        if (c == 'V') { t += 'V'; x = 2 * x + 1; }
        else { t += x % 2 == 0 ? c : c == 'K' ? 'Q' : 'K'; x = (x + (c == 'Q')) / 2; }
    }
    vector<char> b(t.size() + 1, 0);                 // does the token answer B?
    for (size_t i = t.size(); i--;) b[i] = t[i] == 'Q' && !b[i + 1];
    ll top = 1LL << (H + 1 + 3 * g);
    vector<int> cells;
    string w;
    for (const Cut &cut : cuts) {
        if (cut.b != (bool)b[0]) continue;
        for (ll value = top - ((ll)N << (3 * g)); value <= top; value++) {
            if (cut.b && value % 2) continue;
            ll n = cut.b ? value / 2 : value;
            cells = cut.cells;
            for (size_t i = 0; i < t.size() || n; i++) {
                char c = i < t.size() ? t[i] : 'K';
                bool left = i < t.size() && b[i + 1];
                auto put = [&](int p, int q) { cells.push_back(p); cells.push_back(q); };
                if (c == 'V') {
                    if (!n) breaks("a V gets no call", u, x0, value, g);
                    if (!left) { put(0, 1); put(1, 0); n *= 2; }
                    else { put(0, n % 2 == 0); put(0, 1); n -= n % 2 == 0; }
                } else if (!left) {
                    if (c == 'K') { put(0, n % 2); n /= 2; } else put(1, 0);
                } else if (n) { put(0, 1); n = 2 * n - (c == 'K' ? 2 : 1); }
                else put(c == 'Q', 0);
            }
            while (!cells.empty() && !cells.back()) cells.pop_back();
            w.clear();
            size_t i = 0, len = cells.size();
            auto at = [&](size_t j) { return j < len ? cells[j] : 0; };
            while (i < len) {
                if (at(i) && at(i + 1)) {
                    if (at(i + 2) || at(i + 3)) breaks("the new word does not decode", u, x0, value, g);
                    w += 'V'; i += 4;
                } else {
                    if (at(i + 1)) breaks("the new word does not decode", u, x0, value, g);
                    w += at(i) ? 'Q' : 'K'; i += 2;
                }
            }
            int fall = 0;
            for (char c : w) fall += c == 'V' ? -1 : 1;
            int full = H + 3 * g + cut.drop;
            if (fall > full) breaks("the new word falls too far", u, x0, value, g);
            w.append(full - fall, 'K');              // the zeros behind the word are tokens K
            add_low_end(w);
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: lowend H X N G [list]\n"); return 2; }
    H = atoi(argv[1]);
    int X = atoi(argv[2]), N = atoi(argv[3]), G = atoi(argv[4]);
    all_falls("", H);
    while (!todo.empty()) {
        string u = todo.front();
        todo.pop_front();
        for (int e = -X; e <= X; e++)
            for (int g = 0; g <= G; g++) round_of(u, (1LL << H) + e, g, N);
    }
    size_t longest = 0;
    for (const string &w : seen) longest = max(longest, w.size());
    printf("H = %d, x off by at most %d, n short by at most %d 2^(3g), at most %d gains in front: the list closes with %zu "
           "forms, the longest has %zu tokens; no round breaks down\n", H, X, N, G, seen.size(), longest);
    if (argc > 5) for (const string &w : seen) puts(w.c_str());
}
