/* What happens before the head reaches a wall (three 0s in a row to its right)?  Exhaustive test on short tapes.
 *
 *   gcc -O2 -o wall_test wall_test.c
 *   ./wall_test turn N   starts 0^inf F> 1 x 0 0 0, for every x of 2..N cells that ends in 1 1, has no 0 0 0 and does not start with 0 0
 *   ./wall_test left N   starts X 1 0 0 0 with C on the last cell of X, for every X of 1..N cells that starts and ends with 1 and has no 0 0
 *
 * Each run stops when the head reaches the wall.  In state F, A or B it fills all or part of the wall; in state C, D or E it halts there
 * (lean/Wall.lean).  Output: for each kind of start, the state at the wall, and in how many runs the head had turned at the left end
 * (0 0 F> 1, the start not counted) while the wall stood. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *M = "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB";
enum { SIZE = 4000, MID = 2000 };
static unsigned char t[SIZE];
static long count[5][7], turned[5], most;

static void run(int p, int s, int wall, int kind) {
    long turns = 0;
    for (int first = 1; p < wall; first = 0) {
        if (p < 5) { puts("tape too short"); exit(1); }
        if (s == 5 && t[p] && !t[p - 1] && !t[p - 2] && !first) turns++;
        const char *e = M + 7 * s + 3 * t[p];
        if (e[0] == '-') { s = 6; break; }
        t[p] = e[0] - '0'; p += e[1] == 'R' ? 1 : -1; s = e[2] - 'A';
    }
    count[kind][s]++;
    if (turns) turned[kind]++;
    if (turns > most) most = turns;
}

int main(int argc, char **argv) {
    if (argc < 3) return 1;
    int left = !strcmp(argv[1], "left"), n_max = atoi(argv[2]);
    for (int n = left ? 1 : 2; n <= n_max; n++)
        for (long m = 0; m < 1L << n; m++) {            /* bit i = cell i of the word */
            int ok = 1, r = 0;
            if (left) {
                if (!(m & 1) || !(m >> (n - 1) & 1)) continue;
                for (int i = 0; i + 1 < n && ok; i++) ok = (m >> i & 3) != 0;
                while (r < n && m >> (n - 1 - r) & 1) r++;
            } else {
                if ((m >> (n - 2)) != 3 || !(m & 3)) continue;
                for (int i = 0; i + 2 < n && ok; i++) ok = (m >> i & 7) != 0;
            }
            if (!ok) continue;
            memset(t, 0, sizeof t);
            int at = left ? MID : MID + 1;
            for (int i = 0; i < n; i++) t[at + i] = m >> i & 1;
            t[left ? MID + n : MID] = 1;
            if (left) run(MID + n - 1, 2, MID + n + 1, r > 4 ? 4 : r);
            else run(MID, 5, MID + 1 + n, 0);
        }
    for (int k = left; k <= (left ? 4 : 0); k++) {
        if (left) printf("last run of 1s in X %s%d: ", k == 4 ? ">= " : "= ", k); else printf("x ends in 1 1: ");
        for (int s = 0; s < 7; s++) if (count[k][s]) { if (s < 6) printf(" %c %ld", 'A' + s, count[k][s]); else printf(" halt before the wall %ld", count[k][s]); }
        printf("; with a turn first %ld\n", turned[k]);
    }
    printf("most turns in one run: %ld\n", most);
}
