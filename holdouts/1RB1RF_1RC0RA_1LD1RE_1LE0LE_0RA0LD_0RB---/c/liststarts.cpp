// More tests on the lists of counts of letterstreams.cpp (README, "Lists that start large, and why a finite set of fronts is not enough").
// The tie behind a block (h,E) is h' >= w h - t: w = 1 behind R, 3 behind D and F; t from the tenth pass (later pairs).
//   liststarts start M LEN STEPS SEC SEED   random lists that only just keep the ties, every count at least M, followed for STEPS steps: do any halt?
//   liststarts fronts START K SEC           the run of START (0, 1, 2): different fronts, a front being the blocks up to the last count below K
//   liststarts pairs LEN SEC SEED           lists of up to about LEN blocks, counts >= 1000: least constants c for a rule between blocks two or more apart,
//                                           h_j >= W (h_i - c) - t with W the product of the weights between them, raised whenever one step needs it
// g++ -O2 -fopenmp -o liststarts liststarts.cpp
#define main letterstreams_main
#include "letterstreams.cpp"
#undef main
static const char *LET = "RDF";
static const int WT[3] = {1, 3, 3};
static const ll TT[3][3] = {{3, 2, 1}, {3, 2, 1}, {-1, -1, -1}};
static double now() { return double(clock()) / CLOCKS_PER_SEC; }

static int start(ll M, int len, int steps, double sec, int seed) {
  mt19937_64 g(seed);
  auto R = [&](ll n) { return (ll)(g() % n); };
  ll n = 0, halts = 0;
  while (now() < sec) {
    L s = {{M + R(M), LET[R(3)]}}, r;
    int blocks = 2 + R(len), pR = 1 + R(10);
    while ((int)s.size() < blocks) {
      int a = id(s.back().E), b = R(10) < pR ? 0 : 1 + R(2);
      ll h = max(M, WT[a] * s.back().h - TT[a][b] + (R(3) ? 0 : R(4)));
      if (h > (ll)4e15) break;
      s.push_back({h, LET[b]});
    }
    s.push_back({s.back().h * 3 + 100, 'R'});
    n++;
    L q = s;
    for (int k = 0; k < steps; k++, q = r)
      if (!step(q, r)) { if (halts++ < 5) printf("HALT at step %d: %s\n", k, sh(s).c_str()); break; }
  }
  printf("counts at least %lld, up to %d blocks: %lld lists, %lld halts\n", M, len + 2, n, halts);
  return 0;
}

static int fronts(int which, int K, double sec) {
  L s = first(which), r;
  set<string> seen;
  map<int, ll> len;
  vector<size_t> grow;
  ll k = 0;
  for (; now() < sec; k++) {
    if (k > 200) {
      int p = -1;
      for (int i = 0; i < (int)s.size(); i++) if (s[i].h < K) p = i;
      string f;
      for (int i = 0; i <= p; i++) f += (s[i].h < K ? to_string(s[i].h) : "+") + s[i].E + " ";
      seen.insert(f), len[p + 1]++;
    }
    if (!step(s, r)) { puts("HALT"); return 1; }
    s = r;
    if (now() > sec * (grow.size() + 1) / 5) grow.push_back(seen.size());
  }
  printf("start %d, %lld steps, counts below %d: %zu fronts (", which, k, K, seen.size());
  for (size_t x : grow) printf(" %zu", x);
  printf(" ), steps by blocks in the front:");
  for (auto &x : len) printf(" %d:%lld", x.first, x.second);
  puts("");
  return 0;
}

static int pairs(int len, double sec, int seed) {
  mt19937_64 g(seed);
  auto R = [&](ll n) { return (ll)(g() % n); };
  double t[2][3][3], C[2][3][3]; // index 0: later blocks, 1: front
  for (auto *X : {t, C}) for (int f = 0; f < 2; f++) for (auto &row : X[f]) for (double &z : row) z = -4;
  ll n = 0;
  while (now() < sec) {
    int bl = 2 + R(len), pR = 6 + R(5), sl = R(5);
    vector<int> e(bl + 1);
    for (int &x : e) x = R(10) < pR ? 0 : 1 + R(2);
    e[bl] = 0;
    L s, r;
    double far = -1e9; // what the blocks two or more back ask of the next one
    bool ok = true;
    for (int i = 0; i <= bl && ok; i++) {
      ll h = 1000 + R(3000);
      if (i) {
        int a = e[i - 1], b = e[i];
        double need = max(WT[a] * (double)s[i - 1].h - t[i == 1][a][b], far - TT[a][b]);
        h = max<ll>(1000, (ll)ceil(need)) + (R(sl + 1) ? R(4) : R(9) ? 0 : R(60));
        if (i == bl) h = h * 3 + 1000; // stands for the rest of the list
      }
      if (h > (ll)1e15) { ok = false; break; }
      s.push_back({h, LET[e[i]]});
      if (i < bl) {
        if (i) far = max(far, WT[e[i - 1]] * ((double)s[i - 1].h - C[i == 1][e[i - 1]][e[i]]));
        far *= WT[e[i]];
      }
    }
    if (!ok) continue;
    n++;
    if (!step(s, r)) { printf("HALT %s\n", sh(s).c_str()); return 1; }
    r.pop_back();
    int m = r.size();
    for (int i = 0; i + 1 < m; i++) {
      int a = id(r[i].E), b = id(r[i + 1].E);
      double W = 1;
      for (int j = i + 1; j < m; j++) {
        int p = id(r[j - 1].E), q = id(r[j].E);
        if (p > 2 || q > 2) { printf("another letter: %s\n", sh(r).c_str()); return 1; }
        W *= WT[p];
        if (W > 1e6) break;
        if (j == i + 1) t[i == 0][a][b] = max(t[i == 0][a][b], W * r[i].h - r[j].h);
        else {
          double over = W * (r[i].h - C[i == 0][a][b]) - TT[p][q] - r[j].h;
          if (over > 1e-9) C[i == 0][a][b] += ceil(over / W - 1e-9);
        }
      }
    }
  }
  printf("up to %d blocks, %lld lists, no halt; later blocks, t:", len + 2, n);
  for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) printf(" %c%c %.0f", LET[a], LET[b], t[0][a][b]);
  printf(" | c:");
  for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) printf(" %c%c %.0f", LET[a], LET[b], C[0][a][b]);
  puts("");
  return 0;
}

int main(int c, char **v) {
  string m = c > 1 ? v[1] : "";
  auto A = [&](int i, double d) { return c > i ? atof(v[i]) : d; };
  if (m == "start") return start(A(2, 5), A(3, 12), A(4, 80), A(5, 25), A(6, 1));
  if (m == "fronts") return fronts(A(2, 1), A(3, 5), A(4, 25));
  if (m == "pairs") return pairs(A(2, 20), A(3, 25), A(4, 1));
  puts("liststarts start M LEN STEPS SEC SEED | fronts START K SEC | pairs LEN SEC SEED");
  return 1;
}
