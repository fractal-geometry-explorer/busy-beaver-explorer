// A finite list of cases for 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA that is closed under reading one more cell, tested
// on random words. A test, not a proof.
//
//   g++ -O2 -std=c++17 case_list.cpp -o case_list
//   ./case_list SEED SECONDS1 SECONDS2 [list]
//
// The head has just reached a cell on the right for the first time, in state s, with a word w (blocks of ones, single 0s)
// to its left. The case of (s, w) holds: s; the label and the size of the last block (exact up to 6, then modulo 4); the
// same for the block before it if the last block has 1 or 2 ones; whether w is the whole tape; whether w ends in a 0;
// and how many ones in a row were read last (0 to 3). The label of a block says what the row of blocks before it looks
// like: o = (odd, 2 or 3) repeated, t = the same and then one odd block, x = anything else.
//
// Part 1 collects cases: random words, the head in D on their right, then the cells 1010 and blocks of 3 or more ones, as
// in a clock; from the first pair of ones on every case is kept. No case may have the state D, E or F.
// Part 2 takes random words of a listed case, lets the machine read one cell (after fewer than three ones in a row it
// must be a 1), and looks for a halt, a state D, E or F, or a case that is not on the list, which is then added.
#include <bits/stdc++.h>
using namespace std;
enum { A, B, C, D, E, F, HALT = 9 };
static const int WRITE[6][2] = {{1, 0}, {1, 0}, {1, 1}, {1, 1}, {HALT, 1}, {0, 1}};
static const int MOVE[6][2] = {{1, -1}, {1, 1}, {-1, -1}, {1, -1}, {0, 1}, {1, 1}};
static const int NEXT[6][2] = {{B, C}, {C, A}, {D, A}, {E, D}, {A, F}, {D, A}};

const int TAPE = 20000, ORIGIN = 15000, FAR = ORIGIN - 3900, EXACT = 6;
const long STEP_LIMIT = 200000;
static unsigned char tape[TAPE];
mt19937_64 rng;

vector<int> random_word() {
    vector<int> w;
    for (int n = 1 + rng() % 5; n; n--) {
        int z = rng() % 8;
        w.push_back(z < 4 ? 1 + rng() % 2 : z < 6 ? 1 + rng() % 6 : 1 + rng() % 20);
    }
    return w;
}

// writes w and returns the first cell right of it
int put(const vector<int> &w, bool zero) {
    memset(tape + ORIGIN - 4000, 0, 4900);
    int p = ORIGIN;
    for (size_t i = 0; i < w.size(); i++) {
        if (i) p++;
        for (int j = 0; j < w[i]; j++) tape[p++] = 1;
    }
    return p + zero;
}

// from the cell `head` in `state` to the first visit of `end`: the state there, -1 for a halt, -2 if it takes too long
int run_to(int head, int state, int end) {
    for (long k = 0; head < end; k++) {
        int x = tape[head];
        if (WRITE[state][x] == HALT) return -1;
        if (k > STEP_LIMIT || head < FAR) return -2;
        tape[head] = WRITE[state][x], head += MOVE[state][x], state = NEXT[state][x];
    }
    return state;
}

string case_of(int end, int state, int ones) {
    vector<int> size;  // from the right
    int i = end - 1;
    bool zero = !tape[i];
    if (zero) i--;
    while (tape[i]) {
        int n = 0;
        while (tape[i]) n++, i--;
        size.push_back(n), i--;
    }
    int n = size.size();
    string label(n, 'o');
    char st = 'o';
    for (int j = n - 1; j >= 0; j--) {
        label[j] = st;
        int b = size[j];
        st = st == 'o' ? (b % 2 ? 't' : 'x') : st == 't' ? (b == 2 || b == 3 ? 'o' : 'x') : 'x';
    }
    int shown = min(n, n > 1 && size[0] <= 2 ? 2 : 1);
    string s(1, 'A' + state);
    for (int j = shown - 1; j >= 0; j--) {
        int b = size[j];
        s += string(" ") + label[j] + (b <= EXACT ? to_string(b) : to_string(EXACT + 1 + (b - EXACT - 1) % 4) + "+");
    }
    if (n <= shown) s += " whole";
    if (zero) s += " 0";
    return s + " /" + to_string(ones);
}

int main(int argc, char **argv) {
    if (argc < 4) return fprintf(stderr, "usage: case_list SEED SECONDS1 SECONDS2 [list]\n"), 2;
    rng.seed(atoll(argv[1]));
    double part1 = atof(argv[2]), part2 = part1 + atof(argv[3]);
    auto now = [] { return (double)clock() / CLOCKS_PER_SEC; };
    set<string> cases;
    long words = 0, wrong_state = 0;
    while (now() < part1) {
        auto w = random_word();
        if (w.back() % 2) w.back()++;  // the head comes out in D to the right of an even block and a 0
        int start = put(w, true), gap = 2 + rng() % 12, length = 16 + rng() % 30;
        string cells = "1010";
        for (int ones = 0; (int)cells.size() < length;) {
            bool zero = ones >= 3 && rng() % gap == 0;
            cells += zero ? '0' : '1';
            ones = zero ? 0 : ones + 1;
        }
        for (int i = 0; i < length; i++) tape[start + i] = cells[i] - '0';
        words++;
        bool pair = false;
        for (int i = 1, state = D, ones = 0; i <= length; i++) {
            state = run_to(start + i - 1, state, start + i);
            if (state < 0) {
                if (state == -1 && pair) wrong_state++;
                break;
            }
            ones = cells[i - 1] == '1' ? min(ones + 1, 3) : 0;
            pair |= ones >= 2;
            if (!pair) continue;
            if (state >= D) wrong_state++;
            cases.insert(case_of(start + i, state, ones));
        }
    }
    printf("part 1: %ld words, %zu cases, %ld times a halt or D, E, F\n", words, cases.size(), wrong_state);

    long reads = 0, added = 0, dangerous = 0;
    double last_added = 0;
    while (now() < part2) {
        auto w = random_word();
        bool zero = rng() & 1;
        int state = rng() % 3, ones = rng() % 4, end = put(w, zero);
        if (!cases.count(case_of(end, state, ones))) continue;
        int cell = ones == 3 ? rng() & 1 : 1;
        tape[end] = cell;
        int next = run_to(end, state, end + 1);
        if (next == -2) continue;
        reads++;
        if (next == -1 || next >= D) { dangerous++; continue; }
        if (cases.insert(case_of(end + 1, next, cell ? min(ones + 1, 3) : 0)).second) added++, last_added = now() - part1;
    }
    printf("part 2: %ld cells read, %ld times a halt or D, E, F; %ld cases added, the last after %.1f s; %zu cases\n",
           reads, dangerous, added, last_added, cases.size());
    if (argc > 4) for (auto &s : cases) puts(s.c_str());
    return wrong_state || dangerous;
}
