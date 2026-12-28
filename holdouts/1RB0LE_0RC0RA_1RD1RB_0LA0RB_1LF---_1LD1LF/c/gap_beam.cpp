// 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: beam search for bad tapes of the group chain (py/unit_groups.py).
//
// The tape is free: whenever an r enters a group that no r has touched, the search may choose whether that group has
// size 1 or 4, as long as two groups of size 1 are at least 3 groups apart (the gap). It minimises a weighted count of
//   - the words of ORDER neighbouring gaps that are read (counted when an r first enters the group of size 1),
//   - the words of ORDER neighbouring gaps that the letters at the left end will write,
//   - the gain at the left end, half of 5 (letters a) - 7 (letters b): positive if the tape written feeds the long unit.
// Gaps of CLASSES + 2 and more count as one class; each further group of such a gap is counted as well ("extra").
//
//   g++ -O3 -march=native -std=c++17 -o gap_beam gap_beam.cpp
//   ./gap_beam CLASSES ORDER WIDTH ROUNDS TOKEN
// Each line on stdin holds 1 + 2 (CLASSES^ORDER + 1) weights: gain, words read and extra, words written and extra.
// The answer is a number n and n lines "rounds gain counts...": the last three quarters of the best paths with
// different states after the first quarter. TOKEN rewards paths that have used up more of the groups they touched.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <unordered_set>
#include <utility>
#include <vector>

constexpr int MAX_GROUPS = 60, MAX_FEATURES = 434, PATHS = 5;
int classes, words;                  // number of gap classes, classes^order
int longest;                         // gap from which on all gaps are one class
double token;
std::vector<double> weight;

struct State {
    signed char group[MAX_GROUPS];   // touched groups, 2 * size + (holds an r)
    unsigned char length;
    unsigned char since_one;         // groups since the last untouched group of size 1
    unsigned char last_a, odd, letters;  // left end: last letter was a, parity of the aa, letters since the last odd aa
    unsigned short word_in, word_out;
    unsigned short count[MAX_FEATURES], count_start[MAX_FEATURES];
    int gain, gain_start, start;
    float cost, score;
};
using Letters = std::pair<unsigned char, char>;  // position of the group that reads it, letter

void feature(State& s, int k) {
    s.count[k]++;
    s.cost += weight[1 + k];
}

int gap_class(int gap) { return std::max(3, std::min(gap, longest)) - 3; }

void left_end(State& s, char z) {
    int g = z == 'a' ? 5 : -7;
    s.gain += g;
    s.cost += weight[0] * g / 2;
    s.letters++;
    bool wrote_one = false;
    if (z == 'a' && s.last_a) {
        s.odd ^= 1;
        if (s.odd) {
            s.word_out = (s.word_out * classes + gap_class((s.letters + 1) / 2)) % words;
            feature(s, words + 1 + s.word_out);
            s.letters = 0;
            wrote_one = true;
        }
    }
    if (!wrote_one && s.letters >= 2 * longest + 2) {
        s.letters -= 2;
        feature(s, 2 * words + 1);
    }
    s.last_a = z == 'a';
}

// Processes the letters on the stack; every choice of an untouched group adds a state to out.
void run(State s, const Letters* given, int n, std::vector<State>& out) {
    Letters stack[MAX_GROUPS + 20];
    std::copy(given, given + n, stack);
    while (n) {
        auto [p, z] = stack[n - 1];
        if (p >= s.length) {
            if (z != 'r') {
                n--;
                left_end(s, z);
                continue;
            }
            if (s.length >= MAX_GROUPS) return;
            if (s.since_one >= 3) {
                State one = s;
                one.word_in = (one.word_in * classes + gap_class(one.since_one)) % words;
                feature(one, one.word_in);
                one.since_one = 1;
                one.group[one.length++] = 2;
                run(one, stack, n, out);
            }
            if (s.since_one >= longest) feature(s, words);
            else s.since_one++;
            s.group[s.length++] = 8;
            continue;
        }
        n--;
        signed char& g = s.group[p];
        const unsigned char next = p + 1;
        if (!(g & 1)) {
            if (z == 'r') g |= 1, z = 'a';
            stack[n++] = {next, z};
        } else if (z == 'b') {
            g &= ~1;
            stack[n++] = {next, 'r'};
        } else if (g > 3) {
            g = (g >> 1) * 2 - 2 + (z == 'r');
            stack[n++] = {next, 'r'};
            stack[n++] = {next, 'b'};
        } else {  // the group vanishes
            std::memmove(s.group + p, s.group + p + 1, s.length - p - 1);
            s.length--;
            for (int i = 0; i < n; i++) if (stack[i].first > p) stack[i].first--;
            if (z == 'a') stack[n++] = {p, 'a'};
            else stack[n++] = {0, 'r'};
            stack[n++] = {p, 'b'};
        }
    }
    int used = 0;
    for (int i = 0; i < s.length; i++) used += 4 - (s.group[i] >> 1);
    s.score = s.cost - token * used;
    out.push_back(s);
}

unsigned long long hash(const State& s) {
    unsigned long long h = 1469598103934665603ull;
    auto add = [&](int x) { h = (h ^ (x + 77)) * 1099511628211ull; };
    for (int i = 0; i < s.length; i++) add(s.group[i]);
    for (int x : {100, +s.since_one, +s.last_a, +s.odd, +s.letters, +s.word_in, +s.word_out}) add(x);
    return h;
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    classes = atoi(argv[1]);
    longest = classes + 2;
    words = 1;
    for (int i = 0; i < atoi(argv[2]); i++) words *= classes;
    const size_t width = atol(argv[3]);
    const int rounds = atoi(argv[4]), features = 2 * words + 2;
    token = atof(argv[5]);
    if (features > MAX_FEATURES) return 2;
    weight.resize(features + 1);
    while (true) {
        for (double& w : weight) if (scanf("%lf", &w) != 1) return 0;
        std::vector<State> beam(1), found;
        std::memset(&beam[0], 0, sizeof(State));
        beam[0].since_one = 3;
        beam[0].last_a = 1;
        beam[0].letters = 4;
        for (int t = 0; t < rounds; t++) {
            found.clear();
            const Letters source{0, 'r'};
            for (const State& s : beam) run(s, &source, 1, found);
            std::vector<std::pair<float, int>> order;
            for (size_t i = 0; i < found.size(); i++) order.push_back({found[i].score, (int)i});
            std::sort(order.begin(), order.end());
            std::unordered_set<unsigned long long> seen;
            beam.clear();
            for (auto [score, i] : order) {
                if (seen.insert(hash(found[i])).second) beam.push_back(found[i]);
                if (beam.size() >= width) break;
            }
            if (t == rounds / 4)
                for (size_t i = 0; i < beam.size(); i++) {
                    std::memcpy(beam[i].count_start, beam[i].count, sizeof beam[i].count);
                    beam[i].gain_start = beam[i].gain;
                    beam[i].start = i;
                }
        }
        std::vector<std::pair<double, int>> order;
        for (size_t i = 0; i < beam.size(); i++) {
            double cost = weight[0] * (beam[i].gain - beam[i].gain_start) / 2;
            for (int j = 0; j < features; j++) cost += weight[1 + j] * (beam[i].count[j] - beam[i].count_start[j]);
            order.push_back({cost, (int)i});
        }
        std::sort(order.begin(), order.end());
        std::set<int> starts;
        std::vector<int> best;
        for (auto [cost, i] : order)
            if (best.size() < PATHS && starts.insert(beam[i].start).second) best.push_back(i);
        printf("%zu\n", best.size());
        for (int i : best) {
            printf("%d %d", rounds - 1 - rounds / 4, beam[i].gain - beam[i].gain_start);
            for (int j = 0; j < features; j++) printf(" %d", beam[i].count[j] - beam[i].count_start[j]);
            printf("\n");
        }
        fflush(stdout);
    }
}
