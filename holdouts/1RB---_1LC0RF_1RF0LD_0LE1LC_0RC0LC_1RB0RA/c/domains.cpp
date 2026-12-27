// 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA as a list of blocks, and the base-3 ruler of its right-end trips.
//   g++ -O2 -o domains domains.cpp && ./domains 1e11        ruler check (25 s)
//   ./domains 1e9 300000                                    also print "step state ones" after each of the first events
//   DUMP=1 ./domains 1e11 > d.txt                           also print "T trip |l| |r| (12 blocks nearest the head on the left) | (4 on the right)" at every trip; FULL=1 prints all of l every 20,000 trips
// A block is a maximal alternating stretch 0101...; two neighbouring blocks meet in 00 or 11.  Each event below is
// proved for every length by a few machine steps, so a long block costs one event.  Blank tape is blocks "0" of length 1.
// A trip = the head has been 30 or more cells from the right end and is back within 14 of it (in state B).  Trip i = 9q+s,
// y = 8q+1 = 3^v u.  The law: s=0,6: 1 block passed.  s=2,4,5,7: none.  s=1,8: v+1 blocks if u=1 mod 3, else 7 or more.
// s=3: v+2 blocks if u=2 mod 3, else 7 or more.
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef long long ll;
struct Block { int e; ll n; };  // e = symbol at the end nearer the head, n = length
typedef std::vector<Block> Stack;  // back = nearest the head
static int farEnd(const Block &d) { return (d.n & 1) ? d.e : 1 - d.e; }
static void push(Stack &v, Block d) {
  if (!d.n) return;
  if (v.empty()) {
    if (d.n == 1 && d.e == 0) return;
    if (farEnd(d) == 1) d.n++;
    v.push_back(d);
  } else if (v.back().e != farEnd(d)) { v.back().n += d.n; v.back().e = d.e; }
  else v.push_back(d);
}
static Block pop(Stack &v) { if (v.empty()) return {0, 1}; Block d = v.back(); v.pop_back(); return d; }
int main(int argc, char **argv) {
  ll S = (ll)atof(argc > 1 ? argv[1] : "1e10"), show = argc > 2 ? atoll(argv[2]) : 0, k = 1, ev = 0, trip = 0;
  Stack l, r;
  push(l, {1, 1});
  bool right = true, away = false;  // right: B faces r.  otherwise C stands on the last cell of l, a 1
  size_t low = l.size();
  const int LV = 14;
  ll tot[LV] = {0}, bad[LV] = {0}, last[LV] = {0};
  while (k < S) {
    ev++;
    if (l.size() < low) low = l.size();
    ll d = 0; int j = (int)r.size() - 1;
    for (; j >= 0 && d < 30; j--) d += r[j].n;
    if (d >= 30) away = true;
    else if (d < 14 && right && (away || trip == 0)) {
      away = false;
      ll q = trip / 9, s = trip % 9, y = 8 * q + 1, passed = l.size() - low, want = 0; int v = 0;
      while (y % 3 == 0) { y /= 3; v++; }
      bool far = false, ruled = s == 1 || s == 3 || s == 8;
      if (s == 0 || s == 6) want = 1;
      if (s == 1 || s == 8) { want = v + 1; far = y % 3 == 2; }
      if (s == 3) { want = v + 2; far = y % 3 == 1; }
      int b = ruled ? v + 1 : 0; if (b >= LV) b = LV - 1;
      tot[b]++;
      if (far ? passed < 7 : passed != want) { bad[b]++; last[b] = trip; }
      if(getenv("DUMP")){printf("T %lld %zu %zu",trip,l.size(),r.size());int ZZ=getenv("FULL")&&trip%20000==0?(int)l.size():12;for(int z=0;z<ZZ&&z<(int)l.size();z++)printf(" %lld",l[l.size()-1-z].n);printf(" |");for(int z=0;z<4&&z<(int)r.size();z++)printf(" %lld",r[r.size()-1-z].n);printf("\n");}
      trip++; low = l.size();
    }
    if (right) {
      if (!r.empty() && r.back().e == 1) {
        Block w = pop(r); k += w.n;
        push(l, {(int)(w.n & 1 ? 0 : 1), w.n});
        if (w.n & 1) {  // F on the 1 of a 11
          Block x = pop(r);
          if (x.n == 1) { printf("HALT at step %lld\n", k + 1); return 0; }
          k += 2; push(l, {1, 2}); x.n -= 2; push(r, x);
        }
      } else { Block w = pop(r); push(r, {1, w.n - 1}); push(r, {1, 1}); k += 1; right = false; }
    } else {
      ll m = pop(l).n, q = (m - 1) / 4; m -= 4 * q; k += 8 * q; push(r, {1, 4 * q});
      if (m == 2) { k += 5; push(l, {1, 1}); push(l, {1, 1}); right = true; }
      else if (m == 3) { k += 3; for (int i = 0; i < 3; i++) push(r, {0, 1}); }
      else {
        Block y = pop(l);
        if (m == 4) { k += 11; push(l, {1 - y.e, y.n - 1}); push(l, {1, 3}); push(r, {1, 2}); right = true; }
        else if (y.n == 1) { k += 2; push(r, {1, 2}); }
        else { k += 5; push(l, {y.e, y.n - 2}); push(l, {1, 3}); right = true; }
      }
    }
    if (ev <= show) {
      ll ones = 0; for (Stack *v : {&l, &r}) for (Block &b : *v) ones += (b.n + b.e) / 2;
      printf("%lld %c %lld\n", k, right ? 'B' : 'C', ones);
    }
  }
  if (show) return 0;
  printf("steps %lld, events %lld, blocks %zu, trips %lld\n", k, ev, l.size() + r.size(), trip);
  for (int b = 0; b < LV; b++) if (tot[b]) printf("%s%d: %lld trips, %lld off the law, last at trip %lld\n", b ? "3-adic level " : "fixed slots ", b, tot[b], bad[b], last[b]);
}
