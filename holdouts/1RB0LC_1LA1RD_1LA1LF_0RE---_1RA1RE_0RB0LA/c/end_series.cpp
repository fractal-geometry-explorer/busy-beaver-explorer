// end_series.cpp : the right end of the tape alone, and with groups of walls that arrive at any time (see py/series.py).
//   g++ -O3 -std=c++17 -o end_series end_series.cpp
//   ./end_series rest < FILE             each line: the walls, the tokens behind them, the end (as token_run.cpp prints an arrival);
//                                        prints the end at which the visits come to rest, or halt
//   ./end_series mix 1000000 1 < FILE    each line: walls and tokens; so many arrivals drawn from them, 1 to 60 visits apart, 1 is the seed;
//                                        a series is over when the end is 0101 again; prints halts by the number of arrivals in the series, and the shortest
//   ./end_series long 4000 < FILE        the long series by its rule (py/long_series.py), from the end in the file (arrival 6) to arrival 4000: prints each end;
//   ./end_series long 4000 7 < FILE      the extra visits 5 or 10 arrivals apart at random, 7 is the seed: prints the last end only
// A visit: the head comes to the first cell from the left in state A, and it is over when the head leaves the cells there again.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using std::string;
using std::vector;

const char* TABLE[6][2] = {{"1RB", "0LC"}, {"1LA", "1RD"}, {"1LA", "1LF"}, {"0RE", "---"}, {"1RA", "1RE"}, {"0RB", "0LA"}};
const string REST = "0101", WALL_BEFORE = "011";       // the cells in front of the visited ones; a visit leaves 010 there

string token(int x) {
    string t;
    for (int i = 0; i < 3 * x + 2; i++) t += "01";
    return t + "0";
}

// one visit; false if the machine halts
bool visit(string& end) {
    string t = WALL_BEFORE + end;
    long p = WALL_BEFORE.size();
    char q = 'A';
    while (p >= 0) {
        if (p >= (long)t.size()) t += '0';
        const char* rule = TABLE[q - 'A'][t[p] - '0'];
        if (rule[0] == '-') return false;
        t[p] = rule[0], p += rule[1] == 'R' ? 1 : -1, q = rule[2];
    }
    if (q != 'A') exit(3);
    end = "010" + t;
    end.erase(end.find_last_of('1') + 1);
    // settled tokens on the left do not matter any more
    size_t i = 0;
    while (true) {
        size_t j = i;
        while (!end.compare(j, 2, "01")) j += 2;
        if ((j - i) / 2 % 3 != 2 || end.compare(j, 1, "0") || (j + 1 < end.size() && end.compare(j + 1, 3, "010"))) break;
        i = j + 1;
    }
    end.erase(0, i);
    return true;
}

string comes_to_rest(string end) {
    std::unordered_set<string> seen;
    while (seen.insert(end).second) {
        string before = end;
        if (!visit(end)) return "halt";
        if (end == before) return end;
    }
    return "cycle";
}

// is there an extra visit before arrival n?  By the rule if 2n + 1 has an odd number of factors 5
bool by_rule(long n) {
    int fives = 0;
    for (n = 2 * n + 1; n % 5 == 0; n /= 5) fives++;
    return fives % 2;
}

void long_series(string end, long last, int seed) {
    vector<bool> extra(last + 2);
    std::mt19937 random(seed);
    for (long n = 0; n < last + 2; n++) extra[n] = seed ? false : by_rule(n);
    for (long n = 7; seed && n < last + 2; n += random() % 2 ? 5 : 10) extra[n] = true;
    const string walls = "010110010110", plain = walls + token(0) + token(0) + token(1) + token(0) + token(0), before = walls + token(0) + token(0) + token(1) + token(2),
                 after = walls + token(1) + token(0) + token(1) + token(0) + token(0);
    for (long n = 6; n <= last; n++) {
        if (!seed || n == last) printf("%ld %s\n", n, end.c_str());
        end = (extra[n] ? after : extra[n + 1] ? before : plain) + end;
        for (int i = 0; i < 3 + extra[n + 1]; i++) {
            if (visit(end)) continue;
            printf("%ld halt\n", n);
            return;
        }
    }
}

int main(int argc, char** argv) {
    if (argc > 2 && !strcmp(argv[1], "long")) {
        string end;
        std::cin >> end;
        long_series(end, atol(argv[2]), argc > 3 ? atoi(argv[3]) : 0);
        return 0;
    }
    vector<string> cells, names;
    bool rest = argc < 4;
    for (string line; std::getline(std::cin, line);) {
        std::istringstream in(line);
        vector<string> part;
        for (string x; in >> x;) part.push_back(x);
        string t = part[0];
        for (size_t i = 1; i < part.size() - rest; i++) t += token(atoi(part[i].c_str()));
        if (rest) puts(comes_to_rest(t + part.back()).c_str());
        cells.push_back(t), names.push_back(line);
    }
    if (rest) return 0;
    std::mt19937_64 random(atoi(argv[3]));
    std::map<int, long> halts;
    string end = REST, story, shortest;
    long many = atol(argv[2]), series = 0;
    int length = 0;
    for (long n = 0; n < many; n++) {
        size_t i = random() % cells.size();
        int visits = 1 + random() % (random() % 4 ? 8 : 60), v = 0;
        end = cells[i] + end, story += "[" + names[i] + "] ", length++;
        while (v < visits && visit(end)) v++;
        if (v < visits && (halts.empty() || length < halts.begin()->first)) shortest = story + "halt at visit " + std::to_string(v + 1);
        if (v < visits) halts[length]++, end = REST;
        story += std::to_string(v) + " ";
        if (end == REST) series++, length = 0, story = "";
    }
    printf("%ld arrivals, %ld series; halts by length:", many, series);
    for (auto& [n, k] : halts) printf(" %d:%ld", n, k);
    printf("\n%s\n", shortest.c_str());
}
