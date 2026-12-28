// window.c: all states entering N>=X from every odd pass N0 in [X-Y,X): do they all merge, and reach the target event?
// Map in (N, q) with N = x + q - 2, q = y/2 (README, "It is predicted to halt").
// build: gcc -O2 -o window window.c    usage: window N_TARGET Q_TARGET W Y   (e.g. 2270368501379637189 3 1000000000 20000)
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
typedef struct {
  ll N, q;
} S;
static int pass(ll* N, ll* q, int* odd) {
  ll p = *N - *q - 2;
  int j = __builtin_ctzll(p);
  if (j > *q + 1) return 1;
  ll T = (p >> j) + *q + 2 - j;
  int r = __builtin_ctzll(T);
  *q = ((T >> r) + 5) / 2;
  *N += 2 + r;
  *odd = (j == 0);
  return 0;
}
int main(int c, char** v) {
  ll Nt = atoll(v[1]), qt = atoll(v[2]);
  ll W = atoll(v[3]), Y = atoll(v[4]);
  ll X = Nt - W;
  int n = 0;
  S* st = malloc(sizeof(S) * (Y + 10));
  for (ll N0 = X - Y; N0 < X; N0++) {  // odd pass at N0: state after it
    ll N = N0;
    int r = __builtin_ctzll(N);
    ll q = ((N >> r) + 5) / 2;
    N += 2 + r;
    int odd = 0, bad = 0;
    while (N < X) {
      ll Nb = N;
      if (pass(&N, &q, &odd)) {
        bad = 1;
        break;
      }
      if (odd && N < X) {
        bad = 2;
        break;
      }
      (void)Nb;
    }
    if (bad == 1) {
      printf("restart in chain from %lld\n", N0);
      continue;
    }
    if (bad) continue;  // chain ended below X: that N is another N0 in range
    st[n].N = N;
    st[n].q = q;
    n++;
  }
  // dedupe
  int m = 0;
  for (int i = 0; i < n; i++) {
    int d = 0;
    for (int k = 0; k < m; k++)
      if (st[k].N == st[i].N && st[k].q == st[i].q) {
        d = 1;
        break;
      }
    if (!d) st[m++] = st[i];
  }
  printf("entry states: %d distinct (from %d chains)\n", m, n);
  // advance all in lockstep by N; merge equal states
  int alive = m;
  ll lastmerge = X;
  int hit = 0;
  while (alive > 1 || 1) {  // advance the one with smallest N
    int b = -1;
    for (int i = 0; i < alive; i++)
      if (b < 0 || st[i].N < st[b].N) b = i;
    if (st[b].N >= Nt) {
      break;
    }
    if (st[b].N == Nt - 0) {
    }
    int odd;
    if (pass(&st[b].N, &st[b].q, &odd)) {
      printf("restart at N=%lld q=%lld %s\n", st[b].N, st[b].q, (st[b].N == Nt && st[b].q == qt) ? "(target)" : "");
      if (st[b].N == Nt && st[b].q == qt) hit++;
      st[b] = st[--alive];
      if (!alive) break;
      continue;
    }
    for (int i = 0; i < alive; i++)
      if (i != b && st[i].N == st[b].N && st[i].q == st[b].q) {
        st[b] = st[--alive];
        lastmerge = st[i].N;
        break;
      }
  }
  printf("alive at end %d, last merge at Nt-%lld, target restarts hit %d\n", alive, Nt - lastmerge, hit);
  for (int i = 0; i < alive; i++) printf("  survivor N=Nt%+lld q=%lld\n", st[i].N - Nt, st[i].q);
}
