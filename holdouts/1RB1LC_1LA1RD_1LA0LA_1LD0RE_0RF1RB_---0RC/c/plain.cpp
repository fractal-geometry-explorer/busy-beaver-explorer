// Plain simulation of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC from the tape `0 V`, head in A on the blank left of it.
// g++ -O3 -o plain plain.cpp && ./plain 13 1 5 11 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 5 3 3 5 6
// prints: halts after 50912981177 steps   (four minutes)
#include <cstdio>
#include <cstdlib>
#include <vector>
int main(int argc, char **argv) {
    const char *rule[6] = {"1RB1LC", "1LA1RD", "1LA0LA", "1LD0RE", "0RF1RB", "---0RC"};
    std::vector<char> tape(1 << 22, 0);
    long pos = 1 << 21, end = pos + 2;
    for (int i = 1; i < argc; i++, end++)
        for (int r = atoi(argv[i]); r > 0; r--) tape[end++] = 1;
    int state = 0;
    for (long step = 0;; step++) {
        const char *t = rule[state] + 3 * tape[pos];
        if (t[0] == '-') { printf("halts after %ld steps\n", step); return 0; }
        tape[pos] = t[0] - '0';
        pos += t[1] == 'R' ? 1 : -1;
        state = t[2] - 'A';
        if (pos < 1 || pos + 1 >= (long)tape.size()) { puts("tape too short"); return 1; }
    }
}
