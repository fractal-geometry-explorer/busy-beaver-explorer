#include "base.h"
/* Test 1: synthetic starts at d=0 (and d=+-1,+-2): does the machine halt, by type and a parity, j */
static int runk(int t, I a, I j, I r, int maxp, int *hcout) {
    I v[3] = {a, j, r}; 
    for (int p = 0; p < maxp; p++) {
        W s = 0, k = pass(&t, v, &s);
        if (k) continue;
        do { W s1 = 0; int hc = -1; I kk = jump(&t, v, &s1, &hc);
             if (!kk) { *hcout = hc; return p + 1; } } while (!zstart(t, v));
    }
    return 0;
}
int main(void) {
    for (int b = 0; b < 2; b++) for (int dd = -2; dd <= 2; dd++) for (int j = 0; j <= 6; j += 2) {
        int cnt[2] = {0,0}, halt[2] = {0,0}; int hcs[2][100] = {{0}};
        for (I a = 4; a < 3000; a += 3) {
            I r = a / 3 + (b ? 3 : 2) + dd; int hc = -1;
            int h = runk(b ? Y : y, a, j, r, 3, &hc);
            cnt[a & 1]++; if (h == 1) { halt[a & 1]++; if (hc >= 0 && hc < 100) hcs[a & 1][hc]++; }
        }
        printf("%c d=%+d j=%d  a even: %d/%d halt   a odd: %d/%d halt   cases even:", b ? 'Y' : 'y', dd, j, halt[0], cnt[0], halt[1], cnt[1]);
        for (int i = 0; i < 100; i++) if (hcs[0][i]) printf(" %d", i);
        printf("  odd:"); for (int i = 0; i < 100; i++) if (hcs[1][i]) printf(" %d", i);
        printf("\n");
    }
}
