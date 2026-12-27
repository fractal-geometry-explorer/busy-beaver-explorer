// Ties between neighbouring counts in the letter streams of letterstreams.cpp.
// A list is (h,E)(h',E')...; the tie behind E is  h' >= w(E)*h - t(E,E')  with w(R)=1, w(D)=w(F)=3.
//   ties large LISTS H            counts of at least H only: do the constants t settle?
//   ties small LO HI BLOCKS SLACK every list with first count LO..HI whose next counts are the least the tie allows plus 0..SLACK: which halt?
//   ties windows SEC N K STEPS SEED   random lists that keep the ties and whose runs of N blocks (counts cut off at K) were seen before
// g++ -O2 -fopenmp -o ties ties.cpp
#define main letterstreams_main
#include "letterstreams.cpp"
#undef main

static const char *LET = "RDF";
static const int WT[3] = {1, 3, 3};
typedef ll Tie[3][3];
// index 0: the pair at the front of the list, 1: all later pairs
static const Tie SMALL[2] = {{{1, 0, 0}, {2, 2, 2}, {0, 0, 0}}, {{3, 2, 1}, {3, 2, 1}, {-1, -1, -1}}};

static void print_ties(const Tie *T) {
  for (int f = 0; f < 2; f++) {
    printf("%s", f ? "later pairs:" : "front pair: ");
    for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) printf(" %c%c %lld", LET[a], LET[b], T[f][a][b]);
    puts("");
  }
}

static int large(ll lists, ll H) {
  mt19937_64 g(1);
  auto R = [&](ll n) { return (ll)(g() % n); };
  Tie T[2];
  for (auto &t : T) for (auto &row : t) for (ll &x : row) x = NO;
  auto widen = [&](const L &r, int pairs) {
    bool changed = false;
    for (int i = 0; i < pairs; i++) {
      int a = id(r[i].E), b = id(r[i + 1].E);
      if (a > 2 || b > 2) { printf("another letter: %s\n", sh(r).c_str()); exit(1); }
      ll d = WT[a] * r[i].h - r[i + 1].h, &t = T[i > 0][a][b];
      if (d > t) t = d, changed = true;
    }
    return changed;
  };
  for (int i = 0; i < 2000; i++) {
    L s = {{R(14348907) + H * 1000, 'R'}}, r;
    for (int k = 0; k < 6; k++) {
      step(s, r); s = r;
      L q = s; q.push_back(q.back());
      widen(q, q.size() - 1);
    }
  }
  ll last = 0;
  for (ll n = 1; n <= lists; n++) {
    L s = {{H + R(1000), LET[R(3)]}}, r;
    int blocks = 2 + R(6);
    while ((int)s.size() < blocks) {
      int a = id(s.back().E), b = R(3);
      if (T[s.size() > 1][a][b] == NO) b = 0;
      ll t = T[s.size() > 1][a][b];
      if (t == NO) break;
      s.push_back({WT[a] * s.back().h - t + (R(3) ? R(4) : R(5) ? 0 : R(300)), LET[b]});
    }
    if (s.size() < 2) continue;
    s.push_back({s.back().h * 3 + 100000, 'R'}); // stands for the rest of the list; what it hands on is left out
    if (!step(s, r)) { printf("HALT %s\n", sh(s).c_str()); return 1; }
    if (widen(r, (int)r.size() - 2)) last = n;
  }
  printf("%lld lists, no halt; last change of a constant at list %lld\n", lists, last);
  print_ties(T);
  return 0;
}

static int small(int lo, int hi, int blocks, int slack) {
  map<int, pair<ll, string>> halts;
  ll total = 0;
#pragma omp parallel for schedule(dynamic) num_threads(4) reduction(+ : total)
  for (int h0 = lo; h0 <= hi; h0++) {
    L s;
    function<void()> rec = [&]() {
      if ((int)s.size() == blocks) {
        total++;
        L a = s, r;
        a.push_back({a.back().h * 3 + 100, 'R'});
        for (int k = 0; k < 60; k++, a = r)
          if (!step(a, r)) {
#pragma omp critical
            {
              auto &x = halts[h0];
              x.first++;
              if (x.second.empty()) x.second = sh(s) + "at step " + to_string(k);
            }
            break;
          }
        return;
      }
      int a = id(s.back().E);
      for (int b = 0; b < 3; b++)
        for (int j = 0; j <= slack; j++) {
          s.push_back({max<ll>(0, WT[a] * s.back().h - SMALL[s.size() > 1][a][b]) + j, LET[b]});
          rec();
          s.pop_back();
        }
    };
    for (int b = 0; b < 3; b++) { s = {{h0, LET[b]}}; rec(); }
  }
  printf("%lld lists\n", total);
  for (auto &x : halts) printf("first count %d: %lld halt, e.g. %s\n", x.first, x.second.first, x.second.second.c_str());
  return 0;
}

static int windows(double sec, int N, int K, int steps, int seed) {
  mt19937_64 g(seed);
  auto R = [&](ll n) { return (ll)(g() % n); };
  const u64 mask = (1ull << (8 * (N - 1))) - 1; // the N-1 blocks before, one byte each
  Tie T[2] = {{{3, 2, 1}, {3, 2, 1}, {0, 0, 0}}, {{3, 2, 1}, {3, 2, 1}, {-1, -1, -1}}};
  unordered_map<u64, vector<int>> next;
  ll count = 0, widened = 0;
  auto add = [&](const L &r, int last) {
    bool changed = false;
    u64 k = 0;
    for (int i = 0; i <= last; i++) {
      int x = 1 + (int)min<ll>(r[i].h, K) * 7 + id(r[i].E);
      auto &a = next[k];
      if (find(a.begin(), a.end(), x) == a.end()) a.push_back(x), count++, changed = true;
      k = (k * 256 + x) & mask;
      if (i == last) break;
      int p = id(r[i].E), q = id(r[i + 1].E);
      if (r[i].h < K && (r[i + 1].h < K || p > 2 || q > 2)) continue; // both small: the window says it all
      if (p > 2 || q > 2) { printf("another letter: %s\n", sh(r).c_str()); exit(1); }
      ll d = WT[p] * r[i].h - r[i + 1].h, &t = T[i > 0][p][q];
      if (d > t) t = d, widened++, changed = true;
    }
    return changed;
  };
  for (int i = 0; i < 6003; i++) {
    L s = i < 3 ? first(i) : L{{(ll)(g() % (u64)pow(3, 2 + i % 14)), 'R'}}, r;
    for (int k = 0; k < 100; k++, s = r) {
      L q = s;
      for (int z = 0; z < N; z++) q.push_back(q.back());
      add(q, q.size() - 1);
      if (!step(s, r)) abort();
    }
  }
  ll real = count, lists = 0, halts = 0, late[5] = {0};
  widened = 0;
  clock_t t0 = clock();
  for (double t; (t = double(clock() - t0) / CLOCKS_PER_SEC) < sec;) {
    L s;
    u64 k = 0;
    int blocks = 2 + R(8);
    for (int tries = 0; (int)s.size() < blocks && tries < 80; tries++) {
      auto &a = next[k];
      if (a.empty()) break;
      int x = a[R(a.size())] - 1, e = x % 7;
      ll h = x / 7, need = 0;
      if (s.size() && (s.back().h >= K || (h >= K && e < 3 && id(s.back().E) < 3))) {
        if (e > 2) continue;
        int p = id(s.back().E);
        need = WT[p] * s.back().h - T[s.size() > 1][p][e];
      }
      if (h < K && h < need) continue;
      if (h == K) h = max(h, need) + (R(2) ? 0 : R(4) ? R(5) : R(40));
      s.push_back({h, LT[e]});
      k = (k * 256 + x + 1) & mask;
    }
    if (s.size() < 2) continue;
    lists++;
    L q = s, r, out;
    q.push_back({q.back().h * 3 + 100, 'R'});
    bool halt = false;
    for (int j = 0; j < steps && !halt; j++, q = r) {
      halt = !step(q, r);
      if (!j) out = r;
    }
    if (halt) { if (halts++ < 5) printf("HALT %s\n", sh(s).c_str()); continue; }
    if (out.size() < 2) continue;
    out.pop_back();
    if (add(out, out.size() - 1)) late[min(4, (int)(5 * t / sec))]++;
  }
  printf("windows of %d blocks, counts cut off at %d: %lld in real runs, %lld now; %lld lists, %lld halts; ties widened %lld times\n", N, K, real, count, lists, halts, widened);
  printf("lists with something new, by fifth of the time:");
  for (ll x : late) printf(" %lld", x);
  puts("");
  print_ties(T);
  return 0;
}

int main(int argc, char **argv) {
  string m = argc > 1 ? argv[1] : "";
  auto arg = [&](int i, double d) { return argc > i ? atof(argv[i]) : d; };
  if (m == "large") return large(arg(2, 1e6), arg(3, 1000));
  if (m == "small") return small(arg(2, 0), arg(3, 12), arg(4, 5), arg(5, 2));
  if (m == "windows") return windows(arg(2, 40), arg(3, 4), arg(4, 8), arg(5, 8), arg(6, 1));
  puts("ties large LISTS H | small LO HI BLOCKS SLACK | windows SEC N K STEPS SEED");
  return 1;
}
