// How often does a round halt? Weighted copies ("weighted ensemble"): every copy is a zone with n mod 4 and a weight; the copies are kept evenly
// spread over the number of blocks other than 2, so that rare, varied zones get as much work as common ones. The weights keep the estimate
// unbiased when the new bit of n mod 8 in each round is a fair coin. A copy that halts starts again from the zone "3".
//   g++ -O2 -o halt_rate halt_rate.cpp -lgmpxx -lgmp && ./halt_rate SEED SECONDS [COPIES_PER_LEVEL [LEVELS]]
#define main round_map_main
#include "round_map.cpp"
#undef main
struct Copy {
  Z z;
  int c;
  double w;
};
// one round; short zones are simulated directly on a body just long enough, the others go through round1
int step_round(Z& z, mpz_class& n) {
  ll len = 0;
  for (auto& i : z) len += (i.x + 1) * i.c;
  if (len > 700) {
    reach = -1;
    return round1(z, n);
  }
  Z o;
  ll n2, m = 17 + mpz_class((n - 17) % 8).get_si() + 8 * (len / 24);
  int e = sim(z, m, o, n2);
  if (e) return e;
  z = o;
  n = (long)n2;
  return 0;
}
int main(int argc, char** v) {
  const char* M = "1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA";
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char* p = M + 7 * s + 3 * b;
      TT[s][b] = {(signed char)(p[0] - '0'), (signed char)(p[1] == 'R' ? 1 : -1), (signed char)(p[2] == '-' ? -1 : p[2] - 'A')};
    }
  mt19937_64 g(atoi(v[1]));
  double limit = atof(v[2]);
  int per = argc > 3 ? atoi(v[3]) : 60, levels = argc > 4 ? atoi(v[4]) : 45;
  auto t0 = chrono::steady_clock::now();
  auto seconds = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  auto unit = [&] { return (g() >> 11) * 0x1p-53; };
  auto level = [&](const Z& z) {
    ll k = 0;
    for (auto& i : z)
      if (i.x != 2) k += i.c;
    return (int)min<ll>(k, levels);
  };
  vector<Copy> pop(per, Copy{Z{{3, 1}}, 3, 1.0 / per});
  const int warm = 60;  // iterations before counting starts
  long it = 0, rounds = 0, halts = 0, errors = 0;
  double flux = 0, lost = 0;
  vector<double> share(levels + 1), at(levels + 1);
  map<int, pair<double, long>> deep;  // cells read, in steps of 20 (-1: not known): weight and number of rounds
  vector<long> done(levels + 1), hit(levels + 1);
  for (; seconds() < limit; it++) {
    vector<vector<Copy>> strata(levels + 1);
    for (auto& p : pop) {
      int k = level(p.z);
      if (it >= warm) share[k] += p.w, done[k]++;
      mpz_class n((unsigned long)((((g() >> 34) + (1 << 28)) / 4) * 4 + p.c));
      Z old = p.z;
      int e = step_round(p.z, n);
      rounds++;
      if (it >= warm) {
        auto& d = deep[reach < 0 ? -1 : (int)(reach / 20) * 20];
        d.first += p.w, d.second++;
      }
      if (e) {
        if (e == 1) {
          halts++;
          if (it >= warm) flux += p.w, at[k] += p.w, hit[k]++;
          if (hit[k] <= 5)
            printf("HALT weight %.2e n mod 8 = %ld zone %s\n", p.w, mpz_class(n % 8).get_si(), str(old).c_str()), fflush(stdout);
        } else
          errors++, lost += p.w;
        p.z = Z{{3, 1}};
        p.c = 3;
      } else
        p.c = mpz_class(n % 4).get_si();
      strata[level(p.z)].push_back(p);
    }
    if (cache.size() > 400000) cache.clear();
    pop.clear();
    for (auto& s : strata) {  // systematic resampling to `per` copies of equal weight in every level that is occupied
      if (s.empty()) continue;
      double total = 0;
      for (auto& p : s) total += p.w;
      double step = total / per, next = unit() * step, sum = 0;
      for (auto& p : s) {
        sum += p.w;
        while (next < sum && next < total) {
          pop.push_back({p.z, p.c, step});
          next += step;
        }
      }
    }
  }
  long m = max(1l, it - warm);
  printf("iterations %ld rounds %ld halts %ld errors %ld (weight %.1e) copies %zu\n", it, rounds, halts, errors, lost / it,
         pop.size());
  double more = 0;
  puts("cells read at least, share of rounds, rounds");
  for (auto d = deep.rbegin(); d != deep.rend(); ++d)
    more += d->second.first, printf("%d %.2e %ld\n", d->first, more / m, d->second.second);
  printf("halt rate per round %.3e\nlevel share rounds halts halt_share\n", flux / m);
  for (int k = 0; k <= levels; k++)
    if (done[k]) printf("%d %.2e %ld %ld %.2e\n", k, share[k] / m, done[k], hit[k], at[k] / m);
}
