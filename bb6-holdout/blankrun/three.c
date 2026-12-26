/* three: the mark model (fast.h) from blank tape in the states A, C and B, the runs of the three machines of
   ../lean/BB6/Starts.lean, each to the first clean tape of width >= TARGET; stops on a halt or an uncovered round.
   Prints also how the widths of the clean tapes fall mod 6 (4, 0 and 2: start_clean_mod6 and blank_clean_mod6).

   usage: three TARGET [A|B|C]     (all three one after the other, or one) */
#include <stdio.h>
#include <stdlib.h>
#include "fast.h"

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: three TARGET [A|B|C]\n"); return 2; }
    ll target = atoll(argv[1]);
    const char name[3] = {'A', 'C', 'B'};
    const ll first[3] = {10, 6, 8};               /* the first clean tape after blank tape in that state */
    for (int i = 0; i < 3; i++) {
        if (argc > 2 && argv[2][0] != name[i]) continue;
        long long cycles = 0, rounds = 0, mod[6] = {0};
        set_start(first[i]); add_mark(tG, 1); add_mark(tM, first[i] - 2);
        mod[first[i] % 6]++;
        while (realW() < target || !(nm == 2 && MT(1) == tM && realP(1) == realW() - 2)) {
            do_round(); rounds++;
            if (halted || bad) { printf("start %c: STOP after round %lld, halted %d, bad %d\n", name[i], rounds, halted, bad); return 1; }
            if (nm == 2 && MT(1) == tM && realP(1) == realW() - 2) { cycles++; mod[realW() % 6]++; }
        }
        printf("start %c: no halt to the clean tape of width %lld, %lld cycles, %lld rounds; widths mod 6:", name[i],
               (long long)realW(), cycles, rounds);
        for (int j = 0; j < 6; j++) printf(" %lld", mod[j]);
        printf("\n"); fflush(stdout);
    }
    return 0;
}
