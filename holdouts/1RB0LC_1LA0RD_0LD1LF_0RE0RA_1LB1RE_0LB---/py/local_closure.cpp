// Can a closed set of tapes for this transition table be described by short tape pieces?
//
// Tapes are read at the visits (head in state C on a new blank cell at the left end) as words over
// 0, 1 and x^k (x = 011, maximal runs). The length k is kept exactly below K and modulo m from K on.
// The program keeps a set of pieces of d consecutive symbols. It starts with the pieces of the real run,
// builds random tapes whose pieces all lie in the set, runs them, and adds the pieces of all their visits.
// Every tape built this way lies in every closed set that contains the run and is defined by such pieces.
// So a tape that halts shows that no closed set of this kind exists for (K, m, d) or for shorter pieces.
//
//   g++ -O3 -std=c++17 -o local_closure local_closure.cpp
//   ./local_closure K m d start(A|B|E) tapes seed        e.g. ./local_closure 4 3 8 A 4000 1
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> Word;

const char *TABLE = "1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---";
const int N = 1 << 18;
const long REAL_STEPS = 50000000, TAPE_STEPS = 300000;
const size_t MAX_CELLS = 1500;

int K, m, d, writes[6][2], moves[6][2], nextState[6][2];
unsigned char tape[N];
set<Word> pieces, startSet;
map<Word, Word> follow;  // first d-1 symbols of a piece -> possible last symbols (-1 = end of the tape)
vector<Word> starts;

int lengthClass(int k) { return k < K ? k : K + (k - K) % m; }

void learn(const string &t) {
    Word w;
    for (size_t i = 0; i < t.size();) {
        int k = 0;
        while (t.compare(i, 3, "011") == 0) k++, i += 3;
        w.push_back(k ? 2 + lengthClass(k) : t[i++] - '0');
    }
    w.push_back(-1);
    if ((int)w.size() < d) return;
    Word s(w.begin(), w.begin() + d - 1);
    if (startSet.insert(s).second) starts.push_back(s);
    for (size_t i = 0; i + d <= w.size(); i++) {
        Word p(w.begin() + i, w.begin() + i + d);
        if (pieces.insert(p).second) follow[Word(p.begin(), p.end() - 1)].push_back(p.back());
    }
}

// runs from state st at position p; lo..hi is the visited part; returns true when it halts
bool run(int st, int p, int lo, int hi, long steps) {
    for (long n = 0; n < steps; n++) {
        int b = tape[p];
        if (nextState[st][b] < 0) return true;
        tape[p] = writes[st][b];
        p += moves[st][b];
        st = nextState[st][b];
        if (p < 5 || p > N - 5) return false;
        if (p > hi) hi = p;
        if (p < lo) {
            lo = p;
            if (st != 2) continue;
            int e = hi;
            while (e > p && !tape[e]) e--;
            string s;
            for (int i = p; i <= e; i++) s += char('0' + tape[i]);
            if (s.size() > 1) learn(s);
        }
    }
    return false;
}

int main(int argc, char **argv) {
    if (argc != 7) return fprintf(stderr, "usage: local_closure K m d start tapes seed\n"), 2;
    K = atoi(argv[1]), m = atoi(argv[2]), d = atoi(argv[3]);
    long total = atol(argv[5]), halts = 0;
    mt19937_64 rng(atoi(argv[6]));
    for (int s = 0; s < 6; s++)
        for (int b = 0; b < 2; b++) {
            const char *t = TABLE + 7 * s + 3 * b;
            nextState[s][b] = t[0] == '-' ? -1 : t[2] - 'A';
            writes[s][b] = t[0] == '1';
            moves[s][b] = t[1] == 'R' ? 1 : -1;
        }
    run(argv[4][0] - 'A', N - 6000, N - 6000, N - 6000, REAL_STEPS);
    printf("K %d m %d d %d start %s: %zu pieces in the real run\n", K, m, d, argv[4], pieces.size());
    if (starts.empty()) return 1;
    for (long n = 1; n <= total;) {
        Word w = starts[rng() % starts.size()];
        string t;
        auto put = [&](int s) {
            if (s < 2) { t += char('0' + s); return; }
            int k = s - 2;
            if (k >= K) k += m * (rng() % 6);
            while (k--) t += "011";
        };
        for (int s : w) put(s);
        bool closed = false;
        while (t.size() < MAX_CELLS) {
            auto it = follow.find(w);
            if (it == follow.end()) break;
            int s = it->second[rng() % it->second.size()];
            if (s < 0) { closed = true; break; }
            put(s);
            w.erase(w.begin());
            w.push_back(s);
        }
        if (!closed) continue;
        memset(tape, 0, N);
        int p = N / 2;
        for (size_t i = 0; i < t.size(); i++) tape[p + i] = t[i] - '0';
        if (run(2, p, p, p + t.size(), TAPE_STEPS) && ++halts == 1)
            printf("tape %ld halts (head in C on its first cell): %s\n", n, t.c_str());
        n++;
    }
    printf("%ld tapes, %ld halt, %zu pieces\n", total, halts, pieces.size());
}
