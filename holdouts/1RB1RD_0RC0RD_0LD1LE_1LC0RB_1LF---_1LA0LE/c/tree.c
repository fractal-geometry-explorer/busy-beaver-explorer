// tree.c: the 2-adic tree of the chains of even passes after an odd pass at N0 = n + 2^b k (README, "Can the passes be skipped?").
// build: gcc -O3 -march=native -o tree tree.c    usage: tree DEPTH   (34: 2*10^8 nodes, 7 s)
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef __int128 L;
typedef long long ll;
typedef unsigned long long ull;
typedef struct {
  L v, c;
} Q;
static inline int v2L(L x) {
  ull lo = (ull)x;
  if (lo) return __builtin_ctzll(lo);
  ull hi = (ull)(x >> 64);
  return hi ? 64 + __builtin_ctzll(hi) : 200;
}
typedef struct {
  Q N, q, t;
  int st, l;
} C;  // st 0: need r=v2(N) first pass; 1: need j=v2(p); 2: need r=v2(t)
static ll nodes, leaves[100];
static int B;
static int maxl;
static ll ndeep;
static inline void sub(C* s, int bit) {
  Q* a[3] = {&s->N, &s->q, &s->t};
  for (int i = 0; i < 3; i++) {
    if (bit) a[i]->v += a[i]->c;
    a[i]->c <<= 1;
  }
}
// run until stuck (return 0) or done (return 1)
static int run(C* s) {
  for (;;) {
    if (s->st == 0) {
      int r = v2L(s->N.v);
      if (r >= v2L(s->N.c)) return 0;
      Q T = {s->N.v >> r, s->N.c >> r};
      T.v += 5;
      s->q.v = T.v >> 1;
      s->q.c = T.c >> 1;
      s->N.v += 2 + r;
      s->st = 1;
    } else if (s->st == 1) {
      Q p = {s->N.v - s->q.v - 2, s->N.c - s->q.c};
      int j = v2L(p.v);
      if (j >= v2L(p.c)) return 0;
      if (j == 0) return 1;
      s->l++;
      Q t = {(p.v >> j) + s->q.v + 2 - j, (p.c >> j) + s->q.c};
      s->t = t;
      s->st = 2;
    } else {
      int r = v2L(s->t.v);
      if (r >= v2L(s->t.c)) return 0;
      Q w = {s->t.v >> r, s->t.c >> r};
      w.v += 5;
      s->q.v = w.v >> 1;
      s->q.c = w.c >> 1;
      s->N.v += 2 + r;
      s->st = 1;
    }
  }
}
static void dfs(C s, int b) {
  nodes++;
  if (run(&s)) {
    leaves[b]++;
    if (s.l > maxl) maxl = s.l;
    return;
  }
  if (b >= B) {
    ndeep++;
    return;
  }
  C a = s;
  sub(&a, 0);
  dfs(a, b + 1);
  sub(&s, 1);
  dfs(s, b + 1);
}
int main(int c, char** v) {
  B = atoi(v[1]);
  C s = {{0, 1}, {0, 0}, {0, 0}, 0, 0};
  clock_t t = clock();
  dfs(s, 0);
  double sec = (double)(clock() - t) / CLOCKS_PER_SEC;
  printf("nodes %lld  undetermined at depth %d: %lld  maxl %d  %.1f ns/node\n", nodes, B, ndeep, maxl, sec * 1e9 / nodes);
}
