// The list program of lean/ListProg.lean (README.md, "The whole machine as a list program"), with exact step counts.
//   gcc -O3 -march=native -o listprog listprog.c
//   ./listprog check STEPS   the machine and the list program side by side: the whole tape is compared at every stop
//   ./listprog run TRIPS     the list program alone, over that many trips to the right end of the tape
// "run" prints at every doubling of the trips; "stack" is what a stop leaves on the left of the head.  It ends with
// how often the stack is how high (in cells) at the end of a trip.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static int *s, *x;              // the stack and the other blocks, both with the next one last
static ll ns, nx, cs, cx;
static int m;                   // the first block
static ll steps;
static int end;                 // the last sweep turned at the right end of the tape
static void room(void) {
  if (ns + 1000000 > cs) s = realloc(s, (cs = 2 * ns + 4000000) * sizeof *s);
  if (nx + 1000000 > cx) x = realloc(x, (cx = 2 * nx + 4000000) * sizeof *x);
  if (!s || !x) { puts("out of memory"); exit(2); }
}
static inline int ps(void) { return ns ? s[--ns] : 0; }
static inline int px(void) { return nx ? x[--nx] : 0; }
static void pop(ll c, ll n) {
  for (;;) {
    ll d = ps(), e = ps();
    steps += 5 * c + 8 * (d - d % 2) + (d % 2 ? 3 : 6);
    if (d % 2 == 0) { s[ns++] = e + 1; m = n + c + d + 1; return; }
    x[nx++] = n + c + d - 1; n = 2; c = e;
  }
}
static void next(void) {        // one step of the list program
  end = 0;
  if (nx + 2 > cx - 500000 || ns > cs - 500000) room();
  if (m == 3) { steps += 9; int t = ps(); pop(t, px() + 4); return; }
  steps += 5;
  s[ns++] = 1; s[ns++] = 0; s[ns++] = 0;
  for (int a = m - 4;;) {
    if (ns + a > cs - 500000) room();
    for (int i = 0; i < a / 2; i++) s[ns++] = 1;
    steps += a - a % 2;
    if (a % 2 == 0) break;
    int y = px();
    s[ns++] = y + 2; steps += 6 + y + 3;
    if (!nx) end = 1;
    a = px();
  }
  if (!nx) end = 1;
  steps += 2;
  int t = ps(); pop(t, px() + 1);
}
// ---- the machine
static const char *M = "1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD";
static unsigned char *t; static ll p, lo, hi, k; static int q;
static int step(void) {
  const char *e = M + 7 * q + 3 * t[p];
  if (e[2] == '-') return 0;
  t[p] = e[0] - '0'; p += e[1] == 'R' ? 1 : -1; q = e[2] - 'A'; k++;
  if (p < lo) lo = p;
  if (p > hi) hi = p;
  return 1;
}
static int same(void) {         // is the tape the one that the lists say?
  if (q != 0 || t[p]) return 0;
  ll z = p - 1;
  for (ll i = ns; i-- > 0;) { if (t[z--]) return 0; for (int j = 0; j < s[i]; j++) if (!t[z--]) return 0; }
  for (; z >= lo; z--) if (t[z]) return 0;
  z = p + 1;
  for (int j = 0; j < m; j++) if (!t[z++]) return 0;
  for (ll i = nx; i-- > 0;) { if (t[z++]) return 0; for (int j = 0; j < x[i]; j++) if (!t[z++]) return 0; }
  for (; z <= hi; z++) if (t[z]) return 0;
  return 1;
}
int main(int c, char **v) {
  if (c < 3) return 2;
  ll lim = atof(v[2]), stops = 0, trips = 0;
  room();
  s[ns++] = 1; m = 3; steps = 20;           // the tape after 20 steps
  if (!strcmp(v[1], "check")) {
    t = calloc(1 << 26, 1); p = lo = hi = 1 << 25;
    for (;;) {
      while (k < steps) if (!step()) { printf("the machine halts at step %lld\n", k); return 1; }
      if (!same()) { printf("DIFFERENT at step %lld, stop %lld\n", k, stops); return 1; }
      if (k > lim) break;
      if (m == 4 && !nx) { puts("the last stop"); return 1; }
      next(); stops++; trips += end;
    }
    printf("%lld stops (%lld trips to the right end) up to step %lld: every tape and every step count agree\n", stops, trips, k);
    return 0;
  }
  static ll hist[100000];
  ll shown = 1000, top = 0;
  while (trips < lim) {
    if (m == 4 && !nx) { printf("THE MACHINE HALTS after stop %lld, step %lld\n", stops, steps); return 1; }
    next(); stops++;
    ll h = 0;
    for (ll i = 0; i < ns; i++) h += s[i] + 1;
    if (h > top) top = h;
    if (!end) continue;
    trips++; hist[h < 100000 ? h : 99999]++;
    if (trips == shown || trips == lim) {
      ll w = h + m + 1;
      for (ll i = 0; i < nx; i++) w += x[i] + 1;
      printf("%lld trips, %lld stops, %.4g steps: tape %lld cells, %lld blocks, highest stack since the last line %lld cells\n",
             trips, stops, (double)steps, w, nx + 1, top);
      fflush(stdout); shown *= 2; top = 0;
    }
  }
  puts("height of the stack in cells: share of the trips that end with at least that height");
  for (ll h = 0, sum = 0; h < 100000; h++) { if (h % 20 == 0 && trips > sum) printf("  %lld  %.3g\n", h, (double)(trips - sum) / trips); sum += hist[h]; }
  return 0;
}
