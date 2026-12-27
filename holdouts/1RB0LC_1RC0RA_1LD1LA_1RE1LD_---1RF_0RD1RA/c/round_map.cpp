// The round map of 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA, computed with an exact simulator that skips whole clocks.
//
//   g++ -O2 -std=c++17 round_map.cpp -o round_map && ulimit -s unlimited
//   ./round_map trips SEED SECONDS MAXBLOCK        one trip on random words: the fast simulator against plain steps
//   ./round_map round SEED SECONDS MAXBLOCK STYLE  one round on random words: does it halt exactly on the full row?
//                                                  STYLE 0 any, 1 near a full row, 2 long last block, 3 follow rounds
//   ./round_map table SEED SECONDS MAXBLOCK        the table of trips by the last block, on random words
//   ./round_map ticks SEED SECONDS                 how many ticks a word lasts: the four rules of the README
//   ./round_map law SEED SECONDS MAXBLOCK          the law of two pairs, and how many of the clocks were broken
//   ./round_map run STEPS                          the real run: every round against the round map
//
// A word is a list of blocks of ones separated by single 0s, on a blank tape. It is stored as its block sizes; a
// last entry 0 means that the word ends in a 0. The head is only watched when it first reaches a new cell on the right
// (state s, word w to its left). trip(s, w) starts on the last cell of w in state s and ends when the head leaves w to
// the right. A block of b >= 4 ones is a clock: the word before it is asked again and again, and the answers B are its
// ticks. The simulator follows those answers until they repeat, so a clock with 2^60 ticks costs no more than a short one.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef vector<short> Word;
enum { A, B, C, D, E, F, HALT = 9 };

static const int WRITE[6][2] = {{1, 0}, {1, 0}, {1, 1}, {1, 1}, {HALT, 1}, {0, 1}};
static const int MOVE[6][2] = {{1, -1}, {1, 1}, {-1, -1}, {1, -1}, {0, 1}, {1, 1}};
static const int NEXT[6][2] = {{B, C}, {C, A}, {D, A}, {E, D}, {A, F}, {D, A}};

struct TooLong {};
struct Halted {};
struct WordHash {
    size_t operator()(const Word &w) const {
        u64 h = 1469598103934665603ull;
        for (short x : w) h = (h ^ (u64)x) * 1099511628211ull, h ^= h >> 29;
        return h;
    }
};
typedef pair<int, Word> Exit;  // the state in which the head leaves, and the new word

const int MAX_DEPTH = 3000;
long max_asks = 4000;  // questions to one word before giving up
long work = 0, work_limit = 2000000, broken_clocks = 0;
int depth = 0;
unordered_map<Word, Exit, WordHash> memo[4];

Exit trip(int s, const Word &w);

void append(Word &w, int cell) {
    if (cell) {
        if (w.empty()) w.push_back(1);
        else w.back()++;  // a trailing 0 becomes a block of size 1
    } else {
        if (w.empty() || w.back() == 0) throw Halted();  // two 0s in a row: outside the class of words
        w.push_back(0);
    }
}

// The head stands in state s just right of w and the cell there holds `cell`: go on until it leaves to the right.
void read_cell(int &s, Word &w, int cell) {
    while (true) {
        if (++work > work_limit) throw TooLong();
        if (WRITE[s][cell] == HALT) throw Halted();
        int written = WRITE[s][cell], move = MOVE[s][cell];
        s = NEXT[s][cell];
        if (move == 1) { append(w, written); return; }
        Exit e = trip(s, w);
        s = e.first, w = e.second, cell = written;
    }
}

// trip(D, q 0 1^b) for b >= 3. The first pass turns the block into 1010 and digits of four cells, lowest first (1110 is
// the digit 1, 1111 the digit 0), and then r ones, b - 3 = 4 digits + r. Each answer B of q adds one to the number.
Exit clock_trip(Word q, int b) {
    int digits = (b - 3) / 4, r = (b - 3) % 4;
    if (digits > 62) throw TooLong();
    const u64 end = 1ull << digits;
    u64 ticks = 0;
    unordered_map<Word, u64, WordHash> seen;  // word -> number of ticks when it was first asked
    vector<pair<Word, u64>> asked;
    while (true) {
        auto it = seen.find(q);
        if (it != seen.end()) {  // the answers repeat from here on
            u64 start = it->second, period = ticks - start;
            if (period == 0) throw runtime_error("the head is asked for ever without a tick");
            u64 want = start + (end - start) % period;
            if (want == start) want = ticks;
            if (want == ticks) break;
            size_t i = 1;
            while (!(asked[i].second == want && asked[i - 1].second == want - 1)) i++;
            q = asked[i].first;
            break;
        }
        seen[q] = ticks;
        asked.push_back({q, ticks});
        if ((long)asked.size() > max_asks) throw TooLong();
        Exit e = trip(A, q);
        q = e.second;
        if (e.first == B) {
            if (++ticks == end) break;
        } else if (e.first != C) {  // the clock is broken: the head walks over what is written there now
            broken_clocks++;
            int s = e.first;
            for (int cell : {1, 0, 1, 0}) read_cell(s, q, cell);
            for (int i = 0; i < digits; i++) {
                for (int j = 0; j < 3; j++) read_cell(s, q, 1);
                read_cell(s, q, (ticks >> i & 1) ? 0 : 1);
            }
            for (int i = 0; i < r; i++) read_cell(s, q, 1);
            return {s, q};
        }
    }
    auto ones = [&](int k) { while (k--) append(q, 1); };
    append(q, 0);
    if (r == 0) { ones(b - 2); append(q, 0); ones(1); return {B, q}; }
    if (r == 1) { ones(b - 3); append(q, 0); ones(1); append(q, 0); return {A, q}; }
    if (r == 2) { ones(b); return {B, q}; }
    ones(b - 1); append(q, 0);
    return {A, q};
}

Exit trip_uncached(int s, const Word &w) {
    if (++work > work_limit) throw TooLong();
    if (w.empty()) {  // the head stands on the blank tape left of everything
        Word one{1};
        if (s == A) return {B, one};
        if (s == D) return {E, one};
        int state = E;
        read_cell(state, one, 1);
        return {state, one};
    }
    if (w.back() == 0) {
        Word u(w.begin(), w.end() - 1);
        if (s == C) {
            Exit e = trip(D, u);
            read_cell(e.first, e.second, 1);
            return e;
        }
        u.back()++;
        return {s == A ? B : E, u};
    }
    int b = w.back();
    Word q(w.begin(), w.end() - 1);
    if (s == D) {
        if (b >= 3) return clock_trip(q, b);
        for (int i = 0; i <= b; i++) append(q, 1);
        return {b == 1 ? F : A, q};
    }
    // In A and C the head crosses the block leaving 0s and 1s in turn, and then meets the 0 before the block.
    int last = s == A ? 0 : 1, state;
    if ((s == A) == (b % 2 == 0)) {
        append(q, 1);
        state = B;
    } else {
        Exit e = trip(D, q);
        state = e.first, q = e.second;
        read_cell(state, q, 1);
    }
    for (int i = b - 1; i >= 0; i--) read_cell(state, q, (i & 1) ? !last : last);
    return {state, q};
}

Exit trip(int s, const Word &w) {
    auto it = memo[s].find(w);
    if (it != memo[s].end()) return it->second;
    if (++depth > MAX_DEPTH) throw TooLong();
    Exit e = trip_uncached(s, w);
    depth--;
    memo[s].emplace(w, e);
    return e;
}

void trim_memo() {
    if (memo[A].size() + memo[C].size() + memo[D].size() > 3000000)
        for (auto &m : memo) m.clear();
}

// ---- plain simulation, for the comparisons ----
const int TAPE = 70000, ORIGIN = 60000;
static unsigned char tape[TAPE];

bool plain_trip(int s, const Word &w, long limit, Exit &out) {
    memset(tape + ORIGIN - 8000, 0, 9000);
    int end = ORIGIN;
    for (size_t i = 0; i < w.size(); i++) {
        if (i) end++;
        for (int j = 0; j < w[i]; j++) tape[end++] = 1;
    }
    int head = end - 1;
    for (long k = 0; head < end; k++) {
        if (k > limit || head < ORIGIN - 7900) return false;
        int x = tape[head];
        if (WRITE[s][x] == HALT) { out = {HALT, {}}; return true; }
        tape[head] = WRITE[s][x], head += MOVE[s][x], s = NEXT[s][x];
    }
    Word blocks;
    int i = end - 1;
    bool zero = !tape[i];
    if (zero) i--;
    while (tape[i]) {
        int n = 0;
        while (tape[i]) n++, i--;
        blocks.push_back(n), i--;
    }
    reverse(blocks.begin(), blocks.end());
    if (zero) blocks.push_back(0);
    out = {s, blocks};
    return true;
}

string show(const Word &w) {
    string s;
    for (short x : w) s += to_string(x) + " ";
    return s;
}

// The full row: blocks odd, 2 or 3, odd, 2 or 3, ..., from the left end, the last one being 2 or 3.
bool full_row(const Word &w) {
    for (size_t i = 0; i < w.size(); i++)
        if (i % 2 == 0 ? w[i] % 2 == 0 : w[i] != 2 && w[i] != 3) return false;
    return w.size() % 2 == 0;
}

enum Outcome { NEXT_ROUND, HALTS, NO_RETURN };

// One round: from `v 0 1 0 1 1` with the head in C on the blank cell to its right, to the next tape of this form.
Outcome one_round(Word &v, string &path) {
    v.push_back(1), v.push_back(2);
    int s = C;
    try {
        for (int i = 0; i < 12; i++) {
            read_cell(s, v, 0);
            path += char('A' + s);
            size_t n = v.size();
            if (s == C && n >= 3 && v[n - 1] == 2 && v[n - 2] == 1) {
                v.resize(n - 2);
                return NEXT_ROUND;
            }
        }
    } catch (Halted &) {
        return HALTS;
    }
    return NO_RETURN;
}

double seconds() { return (double)clock() / CLOCKS_PER_SEC; }

int check_trips(u64 seed, double limit, int max_block) {
    mt19937_64 rng(seed);
    long words = 0, wrong = 0, unfinished = 0;
    while (seconds() < limit) {
        Word w;
        for (int n = 1 + rng() % 6; n; n--) {
            int z = rng() % 8;
            w.push_back(z < 4 ? 1 + rng() % 3 : z < 6 ? 1 + rng() % 6 : 1 + rng() % max_block);
        }
        if (rng() % 4 == 0) w.push_back(0);
        const int starts[3] = {A, C, D};
        int s = starts[rng() % 3];
        Exit fast, plain;
        if (!plain_trip(s, w, 300000, plain)) { unfinished++; continue; }
        work = 0, depth = 0;
        try {
            fast = trip(s, w);
        } catch (Halted &) {
            fast = {HALT, {}};
        } catch (TooLong &) {
            unfinished++;
            continue;
        }
        words++;
        if (fast != plain) {
            if (wrong++ < 5) printf("WRONG %c, %s: fast %d %s plain %d %s\n", 'A' + s, show(w).c_str(), fast.first,
                                    show(fast.second).c_str(), plain.first, show(plain.second).c_str());
        }
        trim_memo();
    }
    printf("%ld words compared, %ld wrong, %ld not finished\n", words, wrong, unfinished);
    return wrong != 0;
}

int check_round(u64 seed, double limit, int max_block, int style) {
    mt19937_64 rng(seed);
    long words = 0, bad = 0, unfinished = 0, halts = 0;
    map<string, long> last_block;
    Word followed;
    long longest = 0;
    while (seconds() < limit) {
        Word w = followed;  // style 3: go on from the word that the last round gave, on average for 20 rounds
        followed.clear();
        int n = w.empty() ? 1 + rng() % 7 : 0;
        for (int i = 0; i < n; i++) {
            int z = rng() % 8;
            if (style == 1 && rng() % 3) w.push_back(i & 1 ? 2 + rng() % 2 : 1 + 2 * (rng() % 3));  // near the full row
            else w.push_back(z < 4 ? 1 + rng() % 3 : z < 6 ? 1 + rng() % 6 : 1 + rng() % max_block);
        }
        if (style == 2 && n) w.back() = 1 + rng() % max_block;
        Word v = w;
        string path;
        work = 0, depth = 0, words++;
        Outcome o;
        try {
            o = one_round(v, path);
        } catch (TooLong &) {
            unfinished++;
            continue;
        }
        halts += o == HALTS;
        bool ok = full_row(w) ? o == HALTS : o == NEXT_ROUND && path == "BC" && v.back() != 2 && v.back() != 3;
        if (!ok && bad++ < 5) printf("BAD %s, outcome %d, path %s\n", show(w).c_str(), o, path.c_str());
        if (o == NEXT_ROUND && style == 3 && rng() % 20) {
            followed = v;
            longest = max(longest, accumulate(v.begin(), v.end(), (long)v.size() - 1));
        }
        if (o == NEXT_ROUND) last_block[v.back() < 6 ? to_string(v.back()) : "6 or more"]++;
        trim_memo();
    }
    printf("%ld words, %ld not finished, %ld halt, %ld exceptions, %ld broken clocks\nnew last block:", words,
           unfinished, halts, bad, broken_clocks);
    for (auto &x : last_block) printf("  %s: %ld", x.first.c_str(), x.second);
    if (longest) printf("  (longest word followed: %ld cells)", longest);
    puts("");
    return bad != 0;
}

// The label of the block after w: o after (odd, 2 or 3) repeated, t after the same and one odd block, x otherwise.
char label_after(const Word &w) {
    char st = 'o';
    for (short b : w) st = st == 'o' ? (b % 2 ? 't' : 'x') : st == 't' ? (b == 2 || b == 3 ? 'o' : 'x') : 'x';
    return st;
}

int check_table(u64 seed, double limit, int max_block) {
    mt19937_64 rng(seed);
    long from_a = 0, broken_row = 0, from_d = 0, bad = 0, unfinished = 0;
    while (seconds() < limit) {
        Word q;
        for (int i = 0, n = rng() % 6; i < n; i++)
            q.push_back(rng() % 2 ? (i & 1 ? 2 + rng() % 2 : 1 + 2 * (rng() % 3)) : 1 + rng() % 6);
        int b = 1 + rng() % max_block;
        char label = label_after(q);
        Word w = q;
        w.push_back(b);
        work = 0, depth = 0;
        try {
            Exit e = trip(A, w);
            bool row = label == 'o' && b % 2;
            from_a++, broken_row += row;
            bool ok = row ? e.first >= D : e.first == B || e.first == C;
            if (label != 't' && b >= 3) {
                e = trip(D, w), from_d++;
                Word &v = e.second;
                int s = e.first, last = v.back(), n = v.size();
                if (b % 4 == 3) ok &= (s == B && last == 1) || (s == C && last == 2);
                if (b % 4 == 0) ok &= s == A && last == 0 && v[n - 2] == 1;
                if (b % 4 == 1) ok &= s == B && last != 0;
                if (b % 4 == 2) ok &= s == A && last == 0 && v[n - 2] >= 5;
            }
            if (!ok && bad++ < 5) printf("BAD %s\n", show(w).c_str());
        } catch (Halted &) {
            if (bad++ < 5) printf("HALT %s\n", show(w).c_str());
        } catch (TooLong &) {
            unfinished++;
        }
        trim_memo();
    }
    printf("%ld trips from A (%ld of them on an odd row), %ld from D, %ld exceptions, %ld words not finished\n", from_a,
           broken_row, from_d, bad, unfinished);
    return bad != 0;
}

// The number of answers B before the word answers D or E; -1 if that takes more than `limit` questions.
long ticks_left(Word w, long limit) {
    long ticks = 0;
    for (long i = 0; i < limit; i++) {
        Exit e = trip(A, w);
        if (e.first >= D) return ticks;
        ticks += e.first == B, w = e.second;
    }
    return -1;
}

int check_ticks(u64 seed, double limit) {
    mt19937_64 rng(seed);
    long words = 0, checks = 0, bad = 0;
    auto with = [](Word w, vector<short> more) {
        w.insert(w.end(), more.begin(), more.end());
        return w;
    };
    while (seconds() < limit) {
        Word w;
        for (int n = 1 + rng() % 5; n; n--) w.push_back(1 + rng() % (rng() % 3 ? 4 : 9));
        try {
            work = 0, depth = 0, words++;
            auto check = [&](long small, long large, long factor, long plus) {
                if (small < 0 || large < 0) return;
                checks++;
                if (large != factor * small + plus && bad++ < 5) printf("BAD %s: %ld %ld\n", show(w).c_str(), small, large);
            };
            long own = ticks_left(w, 3000);
            short b = 1 + rng() % 8;
            check(ticks_left(with(w, {b}), 3000), ticks_left(with(w, {short(b + 4)}), 20000), 2, 0);
            check(own, ticks_left(with(w, {1, 1}), 20000), 2, 1);
            check(own, ticks_left(with(w, {1, 2}), 20000), 1, 1);
            check(own, ticks_left(with(w, {2, 1}), 20000), 1, 0);
        } catch (TooLong &) {
        }
        trim_memo();
    }
    printf("%ld words, %ld equations checked, %ld wrong\n", words, checks, bad);
    return bad != 0;
}

int check_law(u64 seed, double limit, int max_block) {
    mt19937_64 rng(seed);
    long words = 0, with_broken = 0, bad = 0, unfinished = 0;
    while (seconds() < limit) {
        Word w;
        for (int n = 1 + rng() % 5, i = 0; i < n; i++) {
            int z = rng() % 8;
            if (rng() % 3) w.push_back(i & 1 ? 2 + rng() % 2 : 1 + 2 * (rng() % 3));
            else w.push_back(z < 4 ? 1 + rng() % 3 : z < 7 ? 1 + rng() % 6 : 1 + rng() % 12);
        }
        w.push_back(1 + rng() % max_block);
        if (label_after(w) == 'o') continue;  // full rows are the exception
        work = 0, depth = 0, broken_clocks = 0;
        try {
            Exit e = trip(D, w);
            bool ok = true;
            for (int k = 1; k <= 4; k++) {
                read_cell(e.first, e.second, 1), read_cell(e.first, e.second, 0);
                ok &= k == 1 ? e.first == B || e.first == C : e.first == B && e.second.back() == 1;
            }
            words++, with_broken += broken_clocks > 0;
            if (!ok && bad++ < 5) printf("BAD %s\n", show(w).c_str());
        } catch (Halted &) {
            if (bad++ < 5) printf("HALT %s\n", show(w).c_str());
        } catch (TooLong &) {
            unfinished++;
        }
        trim_memo();
    }
    printf("%ld words, %ld with a new broken clock, %ld exceptions, %ld not finished\n", words, with_broken, bad, unfinished);
    return bad != 0;
}

int check_run(long steps) {
    vector<unsigned char> t(4000000, 0);
    long head = 2000000, right = head - 1;  // rightmost cell visited so far
    int s = A, rounds = 0;
    Word v;
    work_limit = max_asks = LONG_MAX;
    for (long k = 0; k < steps; k++) {
        if (head > right) {
            right = head;
            long h = head;
            if (s == C && t[h - 1] && t[h - 2] && !t[h - 3] && t[h - 4] && !t[h - 5] && t[h - 6]) {
                Word real;
                for (long i = h - 6; t[i]; i--) {
                    int n = 0;
                    while (t[i]) n++, i--;
                    real.push_back(n);
                }
                reverse(real.begin(), real.end());
                if (rounds) {
                    string path;
                    if (one_round(v, path) != NEXT_ROUND || v != real) {
                        printf("round %d differs at step %ld\n", rounds, k);
                        return 1;
                    }
                }
                v = real, rounds++;
            }
        }
        int x = t[head];
        if (WRITE[s][x] == HALT) { puts("halts"); return 0; }
        t[head] = WRITE[s][x], head += MOVE[s][x], s = NEXT[s][x];
    }
    printf("%d rounds in %ld steps, each one the round map of the one before\n", rounds, steps);
    return 0;
}

int main(int argc, char **argv) {
    string mode = argc > 1 ? argv[1] : "";
    if (mode == "trips" && argc == 5) return check_trips(atoll(argv[2]), atof(argv[3]), atoi(argv[4]));
    if (mode == "round" && argc == 6) return check_round(atoll(argv[2]), atof(argv[3]), atoi(argv[4]), atoi(argv[5]));
    if (mode == "table" && argc == 5) return check_table(atoll(argv[2]), atof(argv[3]), atoi(argv[4]));
    if (mode == "ticks" && argc == 4) return check_ticks(atoll(argv[2]), atof(argv[3]));
    if (mode == "law" && argc == 5) return check_law(atoll(argv[2]), atof(argv[3]), atoi(argv[4]));
    if (mode == "run" && argc == 3) return check_run(atol(argv[2]));
    fprintf(stderr, "usage: see the top of round_map.cpp\n");
    return 2;
}
