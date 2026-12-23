// Exact small-N value of the reachability ceiling.  Only the next-state part of the table matters: a digraph on
// N states with two out-edges per state.  A transition (s, b) is "reachable" when s can be reached from state A.
// One halting transition, placed uniformly: P(it is unreachable) = 1 - E[reachable states]/N.
// Busy Beaver count: each transition halts with probability 1/(N+1); P(no halting transition is reachable from A
// along non-halting transitions) is found by enumerating (N+1)^(2N) tables.
// usage: reach_small N     prints both exact probabilities as fractions
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    int N = atoi(argv[1]); long tot = 1; for (int i = 0; i < 2 * N; i++) tot *= N;
    long sumreach = 0;
    for (long id = 0; id < tot; id++) {
        int nx[12]; long x = id; for (int i = 0; i < 2 * N; i++) { nx[i] = x % N; x /= N; }
        int seen = 1, stack[8], sp = 0; stack[sp++] = 0;
        while (sp) { int s = stack[--sp]; for (int b = 0; b < 2; b++) { int u = nx[2 * s + b]; if (!(seen >> u & 1)) { seen |= 1 << u; stack[sp++] = u; } } }
        sumreach += __builtin_popcount(seen);
    }
    printf("N=%d one_halt: P(halting transition unreachable) = 1 - %ld/(%ld*%d) = %.6f\n", N, sumreach, tot, N, 1 - (double)sumreach / tot / N);
    long tot2 = 1; for (int i = 0; i < 2 * N; i++) tot2 *= N + 1; long safe = 0;
    for (long id = 0; id < tot2; id++) {
        int nx[12]; long x = id; for (int i = 0; i < 2 * N; i++) { nx[i] = x % (N + 1); x /= N + 1; }   // N = halt
        int seen = 1, stack[8], sp = 0, bad = 0; stack[sp++] = 0;
        while (sp && !bad) { int s = stack[--sp]; for (int b = 0; b < 2; b++) { int u = nx[2 * s + b]; if (u == N) { bad = 1; break; } if (!(seen >> u & 1)) { seen |= 1 << u; stack[sp++] = u; } } }
        safe += !bad;
    }
    printf("N=%d busy_beaver: P(no halting transition reachable) = %ld/%ld = %.6f\n", N, safe, tot2, (double)safe / tot2);
    return 0;
}
