// walk.cpp : the number at the left end each time it takes a token (lean/Settled.lean), in a plain run from blank tape.
//   g++ -O2 -o walk walk.cpp && ./walk A 3e9      (state A or B, steps)
//   ./walk A 3e9 all                              only the numbers, one after the other, for py/groups.py
// Every step of the walk is the first `1 (011111)^j 011 | row` after a `11 011 | row`, with the head in state A at the start of the row.
// Printed: how often each number j comes up, and every stretch of at least 40 steps on which it does not change.
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>

static const int WRITE[6][2] = {{1, 0}, {1, 1}, {1, 1}, {0, 0}, {1, 1}, {0, 0}};
static const int MOVE[6][2] = {{1, -1}, {-1, 1}, {-1, -1}, {1, 0}, {1, 1}, {1, -1}};
static const int NEXT[6][2] = {{1, 2}, {0, 3}, {0, 5}, {4, -1}, {0, 4}, {1, 0}};

static std::vector<unsigned char> tape(1 << 24);
static long low;                                    // no cell left of this one has been written

static bool blank_left_of(long p) {
    for (; p > low; p--)
        if (tape[p - 1]) return false;
    return true;
}

// The number at the left end if the head at h stands at the start of a row: j, or -1 for `11 011`, or -2.
static int number(long h) {
    if (tape[h] || !tape[h - 1] || !tape[h - 2] || tape[h - 3] || !tape[h - 4]) return -2;
    if (tape[h - 5] && blank_left_of(h - 5)) return -1;
    long p = h - 4;
    int j = 0;
    for (;; j++, p -= 6) {
        if (!tape[p - 1]) return blank_left_of(p) ? j : -2;
        if (!(tape[p - 2] && tape[p - 3] && tape[p - 4] && !tape[p - 5] && tape[p - 6])) return -2;
    }
}

int main(int argc, char **argv) {
    int state = argv[1][0] - 'A';
    const long steps = (long)atof(argv[2]);
    const bool all = argc > 3;
    long h = tape.size() / 2;
    low = h;
    std::map<int, long> count;
    bool special = false;
    int last = -2;
    long eaten = 0, since = 0;
    for (long k = 0; k < steps; k++) {
        if (state == 0 && h - low < 4000) {
            const int j = number(h);
            if (j == -1) special = true;
            else if (j >= 0 && special) {
                special = false;
                count[j]++;
                if (all) printf("%d\n", j);
                if (j != last) {
                    if (eaten - since >= 40 && !all) printf("steps of the walk %ld to %ld: the number stays %d\n", since, eaten - 1, last);
                    last = j, since = eaten;
                }
                eaten++;
            }
        }
        const int a = tape[h];
        if (NEXT[state][a] < 0) return printf("halt after %ld steps\n", k + 1), 0;
        tape[h] = WRITE[state][a];
        h += MOVE[state][a];
        state = NEXT[state][a];
        if (h < low) low = h;
        if (h < 10 || h > (long)tape.size() - 10) return puts("tape too short"), 1;
    }
    if (all) return 0;
    printf("%ld steps of the walk:", eaten);
    for (auto &c : count) printf("  %d: %ld", c.first, c.second);
    puts("");
}
