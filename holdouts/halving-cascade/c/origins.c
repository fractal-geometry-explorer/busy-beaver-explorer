// Stage 1 of the halt chain (README section 7) in a plain run of one of the nine machines: how does the next head arrive?
//   gcc -O2 -o origins origins.c && ./origins MACHINE ROLES MIRROR STEPS     (roles b c a f, e.g. BCAF; MIRROR 0 or 1)
// One line per c> 0 1 0 0 (which leaves 1 1 1 0 0): orig = distance from the first of these 1s to the place where the
// arriving head had last turned from left to right; exc = how far left the tape is visited before a head moving right
// comes back to that 1; state = the role it comes in (a: stage 2; b: the 1s are erased).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SZ (1 << 24)
static unsigned char t[SZ + 16];
int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: origins MACHINE ROLES MIRROR STEPS\n"); return 2; }
  const char *m = argv[1], *roles = argv[2]; int mirror = atoi(argv[3]); unsigned long long max = atof(argv[4]);
  int wr[12], mv[12], nx[12];
  for (int i = 0; i < 12; i++) {
    const char *p = m + (i / 2) * 7 + (i % 2) * 3;
    wr[i] = p[0] - '0'; mv[i] = ((p[1] == 'R') != mirror) ? 1 : -1; nx[i] = p[2] == '-' ? -1 : p[2] - 'A';
  }
  int o = SZ / 2, s = 0, dir = 1, turned = o, first1 = -1, low = o, from = o, c = roles[1] - 'A';
  unsigned long long at = 0;
  for (unsigned long long n = 0; n < max; n++) {
    int i = 2 * s + t[o];
    if (nx[i] < 0) { printf("HALT %llu\n", n + 1); return 0; }
    if (o < 8 || o > SZ - 8) { fprintf(stderr, "tape too short\n"); return 1; }
    if (first1 < 0) {
      if (dir == 1 && s == c && t[o - 1] && !t[o] && t[o + 1] && !t[o + 2] && !t[o + 3]) { first1 = o - 1; low = o; from = turned; at = n; }
    } else if (dir == 1 && o == first1 && n > at + 3) {
      const char *r = strchr(roles, 'A' + s);
      printf("%llu orig=%d exc=%d state=%c\n", at, first1 - from, first1 - low, r ? "bcaf"[r - roles] : '?'); first1 = -1;
    }
    if (o < low) low = o;
    t[o] = wr[i];
    if (mv[i] == 1 && dir == -1) turned = o;
    o += mv[i]; dir = mv[i]; s = nx[i];
  }
}
