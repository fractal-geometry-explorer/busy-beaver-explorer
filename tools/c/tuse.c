/* tuse: per-transition use counts and first-use step over the first N steps from blank tape. */
#include "tm.h"
int main(int c, char **v) {
    tm_machine m; if (tm_parse(v[1], &m)) return 1; long long N = atoll(v[2]);
    tm_tape t; tm_tape_init(&t, 1 << 20); int st = 0; long long cnt[10][2] = {{0}}, first[10][2], last[10][2] = {{0}};
    for (int i = 0; i < 10; i++) first[i][0] = first[i][1] = -1;
    for (long long k = 1; k <= N; k++) {
        int s = tm_get(&t, t.head); cnt[st][s]++; if (first[st][s] < 0) first[st][s] = k; last[st][s] = k;
        if (!tm_step(&m, &t, &st)) break;
    }
    for (int q = 0; q < m.n; q++) for (int s = 0; s < 2; s++) printf("%c%d %lld %lld %lld\n", 65 + q, s, cnt[q][s], first[q][s], last[q][s]);
    return 0;
}
