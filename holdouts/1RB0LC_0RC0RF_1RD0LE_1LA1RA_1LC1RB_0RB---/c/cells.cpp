// The run from state D cell by cell, from the start form with a front and gates (input as for fronts.cpp), behind which
// stand 200 words and 0011.  Prints after each round the front and the cells behind 001110.
//
//   g++ -O3 -o cells c/cells.cpp
//   ./cells ROUNDS 30 28 1 0 4 1 0 22 0 0
//
// Only for a few rounds: as soon as things reach the end of the tape, a round takes too many steps.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

const char *TABLE = "1RB0LC0RC0RF1RD0LE1LA1RA1LC1RB0RB---";
const char *JOINTS[] = {"", "001010", "00", "011010", "001110"};
const long START = 1 << 20, LAST_STEP = 1500000000;

int main(int argc, char **argv) {
    if (argc < 6 || argc % 3) {
        fprintf(stderr, "usage: cells ROUNDS K WORDS FLAG JOINT WORDS FLAG JOINT ...\n");
        return 1;
    }
    std::string rest, all;
    for (int i = 0; i < 200; i++) rest += "0010";
    rest += "0011";
    for (int i = argc - 3; i >= 3; i -= 3) {
        std::string gate;
        for (int k = 0; k < atoi(argv[i]); k++) gate += "0010";
        rest = gate + "0" + argv[i + 1] + (JOINTS[atoi(argv[i + 2])] + rest).substr(1);
    }
    for (int i = 0; i < atoi(argv[2]); i++) all += "1110";
    all += "1101";
    long head = START + all.size(), first = START, last = START + all.size() + rest.size() + 14;
    all += "001110" + rest;
    std::vector<char> tape(4 * START, 0);
    for (size_t i = 0; i < all.size(); i++) tape[START + i] = all[i] - '0';
    int state = 1, rounds = atoi(argv[1]);
    for (long step = 1; rounds; step++) {
        if (step > LAST_STEP) return puts("too many steps"), 0;
        const char *rule = TABLE + 6 * state + 3 * tape[head];
        if (rule[0] == '-') return puts("halts"), 0;
        tape[head] = rule[0] - '0';
        if (tape[head] && head < first) first = head;
        head += rule[1] == 'R' ? 1 : -1;
        state = rule[2] - 'A';
        if (head > last) last = head;
        while (first < head && !tape[first]) first++;
        // 0^inf (1110)^K 1101 B> 001110 ?
        if (state != 1 || (head - first) % 4 || head - first < 8) continue;
        bool form = true;
        for (int i = 0; i < 6 && form; i++) form = tape[head + i] == (i > 1 && i < 5);
        for (int i = 1; i <= 4 && form; i++) form = tape[head - i] == (i != 2);
        for (long i = first; i < head - 4 && form; i++) form = tape[i] == ((i - first) % 4 != 3);
        if (!form) continue;
        rounds--;
        printf("%ld ", (head - first) / 4 - 1);
        for (long i = head + 6; i < last + 4; i++) putchar('0' + tape[i]);
        puts("");
    }
}
