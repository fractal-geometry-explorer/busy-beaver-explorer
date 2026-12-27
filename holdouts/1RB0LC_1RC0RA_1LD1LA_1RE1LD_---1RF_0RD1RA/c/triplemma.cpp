// Aimed tests of the trip lemma of 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA (README, step 13).
//
// A word is a list of blocks of 1s separated by single 0s, blank tape on its left. A trip starts in A on the
// last cell and ends when the head steps right of the word. Claim tested at every trip, nested ones included:
//   overflow words o (t o)*, o odd, t = 2 or 3, answer D or E; every other word answers B or C;
//   the last block after an answer B is not 2 or 3; the word after an answer C is not an overflow word.
// Trips are computed by descending one block at a time (memoised), which is compared with the plain machine first.
//
//   g++ -O2 -o triplemma triplemma.cpp
//   ./triplemma random SEED SECONDS MAXLEN    words grown from earlier answers
//   ./triplemma loops  SEED SECONDS MAXLEN    the words met while a crossed block of any length counts down
//   ./triplemma aimed  SEED SECONDS           long blocks behind overflow words; counts answers ending 0 11 0 1 0 1
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using std::string;

struct Answer { char state; string word; };

static const int WR[6][2] = {{1, 0}, {1, 0}, {1, 1}, {1, 1}, {-1, 1}, {0, 1}};
static const int MV[6][2] = {{1, -1}, {1, 1}, {-1, -1}, {1, -1}, {1, 1}, {1, 1}};
static const int NX[6][2] = {{1, 2}, {2, 0}, {3, 0}, {4, 3}, {0, 5}, {3, 0}};

static std::unordered_map<string, Answer> memo;
static long exceptions = 0;

// Reading the blocks from the left, is an odd block or a 2 or 3 due next for the word to stay an overflow word?
enum Place { ODD, TWO_THREE, NONE };
struct Scan { Place last; int size; bool overflow; };
static Scan scan(const string& w) {
    Place p = ODD;
    size_t i = 0;
    for (;;) {
        size_t j = i;
        while (j < w.size() && w[j] == '1') j++;
        int k = j - i;
        if (j >= w.size()) return {p, k, p == ODD && k % 2 == 1};
        p = p == ODD ? (k % 2 ? TWO_THREE : NONE) : p == TWO_THREE ? (k == 2 || k == 3 ? ODD : NONE) : NONE;
        i = j + 1;
    }
}

static string ones(int n) { return string(n, '1'); }
static bool ends(const string& a, const string& b) {
    return a.size() > b.size() && a.compare(a.size() - b.size(), b.size(), b) == 0;
}

// the plain machine
static Answer direct(const string& w) {
    std::vector<char> t(400, 0);
    for (char c : w) t.push_back(c - '0');
    int n = t.size(), h = n - 1, q = 0;
    while (h < n) {
        int a = t[h];
        if (h == 0 || WR[q][a] < 0) return {'H', ""};
        t[h] = WR[q][a];
        h += MV[q][a];
        q = NX[q][a];
    }
    size_t i = 0;
    while (!t[i]) i++;
    string s;
    for (; i < t.size(); i++) s += char('0' + t[i]);
    return {char('A' + q), s};
}

static void except(const char* what, const string& w, const string& got) {
    if (exceptions++ < 20) printf("EXCEPTION %s: word %s got %s\n", what, w.c_str(), got.c_str());
}

static Answer trip(const string& w);

// Run the head over the known cells r on the right of word w, from state q, until it leaves on the right.
static Answer cross(string w, char q, string r, const string& whole) {
    size_t i = 0;
    while (i < r.size()) {
        bool one = r[i] == '1';
        if (q == 'A' && one) {
            Answer x = trip(w + "1");
            w = x.word, q = x.state, i++;
        } else if (q == 'C' && one) {
            if (w.back() == '1') {
                Answer x = trip(w);
                w = x.word, q = x.state;
            } else {
                w.back() = '1', q = 'B';
            }
        } else if (q == 'C' || (q == 'D' && one)) {   // D runs left over the last block and fills the 0 before it
            size_t k = 0;
            while (k < w.size() && w[w.size() - 1 - k] == '1') k++;
            string y = k < w.size() ? w.substr(0, w.size() - k - 1) : string();
            r = ones(k + 1) + r.substr(i + 1);
            i = 0, w = y + "1", q = 'E';
        } else {
            if (q == 'E' && !one) {
                printf("HALT inside a trip of %s\n", whole.c_str());
                exit(1);
            }
            int s = q - 'A';
            w += char('0' + WR[s][one]);
            q = 'A' + NX[s][one];
            i++;
        }
    }
    return {q, w};
}

static Answer trip(const string& w) {
    auto it = memo.find(w);
    if (it != memo.end()) return it->second;
    Answer res;
    size_t p = w.rfind('0');
    if (p == string::npos || w.rfind('0', p - 1) == string::npos) {
        res = direct(w);                               // one or two blocks
    } else {
        int v = w.size() - p - 1;
        size_t p2 = w.rfind('0', p - 1);
        int u = p - p2 - 1;
        string x = w.substr(0, p2), tail;
        if (v % 2 == 0) {
            res = {'B', w.substr(0, p) + "1"};
            for (int i = 0; i < v / 2; i++) res.word += "01";
        } else if (u == 1) {
            res = {'B', x + "1111"};
            for (int i = 0; i < v / 2; i++) res.word += "01";
        } else {
            string r = "1010" + ones(u - 2) + "0";
            for (int i = 0; i < v / 2; i++) r += "10";
            Answer in = trip(x);
            res = cross(in.word, in.state, r, w);
        }
    }
    if (scan(w).overflow != (res.state == 'D' || res.state == 'E')) except("answer", w, string(1, res.state));
    if (res.state == 'B') {
        int k = scan(res.word).size;
        if (k == 2 || k == 3) except("last block after B", w, res.word);
    }
    if (res.state == 'C' && scan(res.word).overflow) except("overflow after C", w, res.word);
    if (memo.size() < 5000000 && w.size() < 200) memo[w] = res;
    return res;
}

// the word after the first answer B, for a word that does not overflow
static string settle(string w) {
    for (;;) {
        Answer x = trip(w);
        if (x.state != 'C') return x.word;
        w = x.word;
    }
}

int main(int argc, char** argv) {
    if (argc < 4) return puts("see the head of this file"), 2;
    string mode = argv[1];
    std::mt19937_64 g(atoi(argv[2]));
    double seconds = atof(argv[3]);
    int maxlen = argc > 4 ? atoi(argv[4]) : 100;

    for (int i = 0; i < 20000; i++) {
        string w = "1";
        for (int n = 1 + g() % 30; (int)w.size() < n;) w += w.back() == '1' && g() % 3 == 0 ? '0' : '1';
        if (w.back() == '0') w += '1';
        Answer a = trip(w), b = direct(w);
        if (a.state != b.state || a.word != b.word) return printf("DIFFERS on %s\n", w.c_str()), 1;
    }
    puts("block descent = plain machine on 20000 words of up to 31 cells");

    auto t0 = std::chrono::steady_clock::now();
    auto left = [&] { return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < seconds; };
    long starts = 0, trips = 0, hits = 0;
    if (mode == "random") {
        std::vector<string> pool = {"1", "11", "101", "1111", "101101", "110101"};
        std::unordered_set<string> seen;
        const int sizes[] = {1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10, 11, 13};
        while (left()) {
            string w = pool[g() % pool.size()];
            for (int s = 1 + g() % 3; s--;) w += "0" + ones(sizes[g() % 15]);
            if ((int)w.size() > maxlen) continue;
            starts++, trips++;
            Answer a = trip(w);
            string o = a.word.substr(0, a.word.size() - (a.state == 'D' ? 1 : a.state == 'E' ? 2 : 0));
            if ((int)o.size() < maxlen && pool.size() < 400000 && seen.insert(o).second) pool.push_back(o);
            if (memo.size() >= 5000000) memo.clear();
        }
    } else if (mode == "loops") {
        const int sizes[] = {1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9};
        while (left()) {
            string w;
            if (g() % 2) {
                w = ones(1 + 2 * (g() % 5));
                for (int m = g() % 4; m--;) w += "0" + ones(2 + g() % 2) + "0" + ones(1 + 2 * (g() % 5));
            } else {
                for (int m = 1 + g() % 7; m--;) w += (w.empty() ? "" : "0") + ones(sizes[g() % 11]);
            }
            int k = scan(w).size;
            if (k == 2 || k == 3) w += "1111";
            starts++;
            // each pair of 1s of a crossed block sends the word back once with 01 attached
            for (w += "0101"; (int)w.size() < maxlen; trips++) {
                Answer a = trip(w + "01");
                if (a.state != 'B' && a.state != 'C') break;   // already reported
                w = a.state == 'C' ? settle(a.word) : a.word;
                Scan s = scan(w);
                if (s.size > 1 && s.last == ODD) except("long block at an odd place", w, "");
                if (s.size == 1 && s.last != NONE) except("single 1 at a live place", w, "");
            }
            if (memo.size() >= 5000000) memo.clear();
        }
    } else {
        std::map<int, std::pair<long, long>> by;
        while (left()) {
            string x = ones(1 + 2 * (g() % 7));
            for (int m = g() % 4; m--;) x += "0" + ones(2 + g() % 2) + "0" + ones(1 + 2 * (g() % 6));
            x += "011011";
            int u = 23 + 4 * (g() % 8);
            starts++, trips++;
            Answer a = trip(x + "0" + ones(u) + "01");
            string h = a.state == 'C' ? a.word.substr(0, a.word.size() - 1) : a.word;
            by[u].first++;
            if (ends(h, "0110101")) {
                by[u].second++;
                if (hits++ < 5) printf("block of %d behind %s: answer %c, word %s\n", u, x.c_str(), a.state, h.c_str());
            }
            if (memo.size() >= 5000000) memo.clear();
        }
        for (auto& z : by) printf("block %d: %ld of %ld\n", z.first, z.second.second, z.second.first);
    }
    printf("%s: %ld starts, %ld trips, exceptions %ld, endings 0 11 0 1 0 1: %ld\n", mode.c_str(), starts, trips, exceptions, hits);
    return exceptions != 0;
}
