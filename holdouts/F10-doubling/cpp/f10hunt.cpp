// F10 list-map halt hunt: iterates F10.nxt (holdouts/F10-doubling/lean/Doubling.lean) from rd [3,1] with O(1)
// work per frame, and records per-doubling statistics of the wall chains. Follows the longrun checkpoint contract.
//   ./f10hunt <target-records>
// The record list is stored left to right (wall first) in T, without its trailing blocks of one 1 (count t).
// hv frame: cursor c, m scalar, a = T[c-1] (0 at the wall, c == 0), l = T[0..c-2], q scalar, ys = T[c+1..] + t ones.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <csignal>
#include <ctime>
#include <string>
#include <vector>
#include <unistd.h>
typedef long long ll;
using namespace std;

static const int NB = 64, NV = 64;
struct Bin { ll chains = 0, recs = 0; double ehits = 0, ehits_len = 0; ll vh[NV] = {0}; ll near1 = 0; ll maxw = 0;
             double minlogd = 1; ll minlogw = 0; double sumk = 0; ll maxk = 0; };
struct St {
  vector<ll> T; ll t = 0, rec = 0, frames = 0, moves = 0, nchains = 0; Bin bin[NB];
  ll halted = 0; ll haltrec = 0; ll lastw = 0; ll lastwrec = 0; unsigned long long dig = 1469598103934665603ULL;
};
static St S;
static volatile sig_atomic_t stop_flag = 0;
static void on_term(int) { stop_flag = 1; }

static inline int binof(ll r) { int b = 0; while ((2LL << b) <= r) b++; return b; }  // floor(log2 r), r >= 1

static void chain_done(ll w0, int len, ll rec) {
  S.nchains++;
  Bin& B = S.bin[binof(rec)];
  B.chains++;
  B.ehits += 1.0 / (w0 * M_LN2);
  if (len < NV) B.vh[len]++; else B.vh[NV - 1]++;
  if (w0 > B.maxw) B.maxw = w0;
  double lg = log2((double)w0), d = fabs(lg - nearbyint(lg));
  if (d < 0.01) B.near1++;
  if (d < B.minlogd && (w0 & (w0 - 1))) { B.minlogd = d; B.minlogw = w0; }
  S.lastw = w0; S.lastwrec = rec;
  S.dig = (S.dig ^ (unsigned long long)w0) * 1099511628211ULL;
}

// one record. 0 ok, 1 halt H1 (record of blocks all 1), 2 halt H2 (wall, one 1 left, no block on the left)
static int step_record() {
  vector<ll>& T = S.T;
  if (T.empty()) return 1;
  size_t c = T.size() - 1;
  ll m = T[c] - 2, q = 0;
  bool inchain = false; ll w0 = 0; int len = 0;
  for (;;) {
    S.frames++;
    if (c == 0) { if (!inchain) { inchain = true; w0 = m + 3; len = 0; } len++; }
    else if (inchain) { inchain = false; chain_done(w0, len, S.rec + 1); }
    if (m >= 2) {
      ll k = m / 2; m -= 2 * k; q += k;
      if (c == 0) { T.insert(T.begin(), k); c = 1; } else T[c - 1] += k;
    }
    if (m == 0) {
      if (c == 0) { T[0] = q + 1; T.insert(T.begin(), {1, 2}); }
      else if (c == 1) { T[1] = q + 1; T[0] += 2; T.insert(T.begin(), 1); }
      else { T[c] = q + 1; T[c - 1] += 2; T[c - 2] += 1; }
      if (inchain) chain_done(w0, len, S.rec + 1);
      while (!T.empty() && T.back() == 1) { T.pop_back(); S.t++; }
      S.rec++;
      Bin& B = S.bin[binof(S.rec)]; B.recs++; B.sumk += T.size(); if ((ll)T.size() > B.maxk) B.maxk = T.size();
      return 0;
    }
    if (c == 0) { if (inchain) chain_done(w0, len, S.rec + 1); return 2; }
    T[c] = q + 2; m = T[c - 1] - 1; c -= 1; q = 0; S.moves++;
  }
}

static string dir;
static void save() {
  string tmp = dir + "/state.txt.tmp", fin = dir + "/state.txt";
  FILE* f = fopen(tmp.c_str(), "w");
  fprintf(f, "F10HUNT1\n%lld %lld %lld %lld %lld %lld %lld %lld %lld %llu\n", S.rec, S.t, S.frames, S.moves, S.nchains,
          S.halted, S.haltrec, S.lastw, S.lastwrec, S.dig);
  fprintf(f, "%zu", S.T.size()); for (ll v : S.T) fprintf(f, " %lld", v); fprintf(f, "\n");
  for (int b = 0; b < NB; b++) {
    Bin& B = S.bin[b];
    fprintf(f, "%d %lld %lld %.17g %lld %lld %.17g %lld %.17g %lld", b, B.chains, B.recs, B.ehits, B.near1, B.maxw,
            B.minlogd, B.minlogw, B.sumk, B.maxk);
    for (int v = 0; v < NV; v++) fprintf(f, " %lld", B.vh[v]);
    fprintf(f, "\n");
  }
  fflush(f); fsync(fileno(f)); fclose(f);
  rename(tmp.c_str(), fin.c_str());
  ll sum = S.t; for (ll v : S.T) sum += v;
  tmp = dir + "/PROGRESS.tmp"; fin = dir + "/PROGRESS";
  f = fopen(tmp.c_str(), "w");
  fprintf(f, "records=%lld chains=%lld halted=%lld blocks=%zu ones=%lld sum=%lld lastw=%lld dig=%016llx\n", S.rec,
          S.nchains, S.halted, S.T.size(), S.t, sum, S.lastw, S.dig);
  fclose(f); rename(tmp.c_str(), fin.c_str());
}

static bool load() {
  FILE* f = fopen((dir + "/state.txt").c_str(), "r");
  if (!f) return false;
  char magic[16]; size_t n;
  if (fscanf(f, "%15s", magic) != 1 || string(magic) != "F10HUNT1") { fprintf(stderr, "bad checkpoint\n"); exit(1); }
  if (fscanf(f, "%lld %lld %lld %lld %lld %lld %lld %lld %lld %llu", &S.rec, &S.t, &S.frames, &S.moves, &S.nchains,
             &S.halted, &S.haltrec, &S.lastw, &S.lastwrec, &S.dig) != 10) exit(1);
  if (fscanf(f, "%zu", &n) != 1) exit(1);
  S.T.resize(n); for (size_t i = 0; i < n; i++) if (fscanf(f, "%lld", &S.T[i]) != 1) exit(1);
  for (int b = 0; b < NB; b++) {
    Bin& B = S.bin[b]; int bb;
    if (fscanf(f, "%d %lld %lld %lg %lld %lld %lg %lld %lg %lld", &bb, &B.chains, &B.recs, &B.ehits, &B.near1, &B.maxw,
               &B.minlogd, &B.minlogw, &B.sumk, &B.maxk) != 10 || bb != b) exit(1);
    for (int v = 0; v < NV; v++) if (fscanf(f, "%lld", &B.vh[v]) != 1) exit(1);
  }
  fclose(f);
  // invariants: blocks >= 1, total length = 2 * records + 4 (observed law; a mismatch means a bad state)
  ll sum = S.t; for (ll v : S.T) { if (v < 1) { fprintf(stderr, "bad block\n"); exit(1); } sum += v; }
  if (!S.halted && sum != 2 * S.rec + 4) { fprintf(stderr, "sum %lld != 2*%lld+4\n", sum, S.rec); exit(1); }
  return true;
}

int main(int argc, char** argv) {
  ll target = atoll(argc > 1 ? argv[1] : "1000000000000");
  dir = getenv("LR_CKPT") ? getenv("LR_CKPT") : ".";
  if (argc > 2 && string(argv[2]) == "--verify") { if (!load()) { printf("no state\n"); return 0; } printf("ok %lld\n", S.rec); return 0; }
  signal(SIGTERM, on_term);
  if (load()) fprintf(stderr, "resumed at record %lld\n", S.rec);
  else { S.T = {1, 3}; S.t = 0; }
  time_t last = time(0);
  while (!S.halted && S.rec < target && !stop_flag) {
    for (int i = 0; i < 4000000 && S.rec < target; i++) {
      int r = step_record();
      if (r) { S.halted = r; S.haltrec = S.rec; break; }
    }
    if (time(0) - last >= 240) { save(); last = time(0); }
  }
  save();
  if (stop_flag) return 3;
  if (S.halted) printf("HALT H%lld at record %lld\n", S.halted, S.haltrec);
  else printf("no halt in %lld records\n", S.rec);
  return 0;
}
