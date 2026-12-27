// Exact simulator of the block-length map of 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF, a checkpointed halt hunt.
//   g++ -O3 -march=native -o hunt hunt.cpp
//   hunt TARGET_MOVES [SECONDS]      state in $LR_CKPT/state (or ./state), chunk end in $LR_DEADLINE; stops after exactly
//                                    TARGET_MOVES moves.  Exit 0: target reached or HALT; 3: time is up.
// PLAIN=1 in the environment does every move by itself (a slow check of the word table in listhunt.h).
// State file: moves, moves that made a new leftmost number, then the left and the right stack (length, numbers, top last).
// The usual moves are in listhunt.h.  A number < 4 at the pointer uses the generic two-stack rules `gen` (DeepMind's proved
// rules, two macro rules joined into one move).
// The machine halts exactly when the pointer meets the leftmost number while it is 2^k - 1.
#include "listhunt.h"
#include <bits/stdc++.h>
using namespace std;
struct G{vector<u64>L,R;};
static void bump(vector<u64>&S,u64 k){if(!k)return;if(S.empty())S.push_back(k-1);else S.back()+=k;}
static bool gen(G&g){auto&L=g.L;auto&R=g.R;if(L.empty())return false;u64 a=L.back(),q=a>>1;L.pop_back();bump(L,q);bump(R,q);
 if(a&1){bump(L,1);R.push_back(0);return true;}
 if(R.empty()){bump(L,3);return true;}
 u64 d=R.back();R.pop_back();
 if(d==0){if(R.empty()){bump(L,6);return true;}return false;}
 if(d==1){bump(L,4);bump(R,1);return true;}
 bump(L,4);L.push_back(d-2);bump(R,1);
 while(true){if(R.empty()){R.push_back(0);break;}u64 e=R.back();R.pop_back();if(!e){bump(R,1);break;}L.push_back(e-1);bump(R,1);}
 return true;}

const int HALF = 1 << 16, LOW = -60000;
static u64 buf[2 * HALF];
static double now() { return chrono::duration<double>(chrono::system_clock::now().time_since_epoch()).count(); }

int main(int argc, char** argv) {
  if (argc < 2) return 1;
  const u64 N = (u64)atof(argv[1]);
  const string D = getenv("LR_CKPT") ? getenv("LR_CKPT") : ".", fn = D + "/state";
  const double t0 = now(), end = getenv("LR_DEADLINE") ? atof(getenv("LR_DEADLINE")) - 20 : t0 + (argc > 2 ? atof(argv[2]) : 1e18);
  const auto T = listhunt::makeTable();
  const bool plain = getenv("PLAIN");
  G g; g.L = {2};
  u64 m = 1, expo = 0;
  {
    ifstream f(fn);
    if (f >> m >> expo) for (auto* S : {&g.L, &g.R}) { size_t n; f >> n; S->resize(n); for (auto& x : *S) f >> x; }
    else m = 1, expo = 0;
  }
  const u64 m0 = m;
  double last = t0;
  auto save = [&](const char* note) {
    auto wr = [&](string p, auto fun) { { ofstream f(p + ".tmp"); fun(f); } rename((p + ".tmp").c_str(), p.c_str()); };
    wr(fn, [&](ofstream& f) {
      f << m << " " << expo << "\n";
      for (auto* S : {&g.L, &g.R}) { f << S->size(); for (u64 x : *S) f << " " << x; f << "\n"; }
    });
    wr(D + "/PROGRESS", [&](ofstream& f) {
      f << note << " moves " << m << " exposures " << expo << " rate " << (m - m0) / (now() - t0 + 1e-9) / 1e6 << "M/s\n";
    });
  };
  while (m < N) {
    if (g.R.empty() || g.R.back() || g.L.empty() || !(g.L.back() & ~2ull)) {
      if (!gen(g)) { save("HALT!!!"); printf("HALT after %llu moves\n", m); return 0; }
      m++;
      continue;
    }
    u64* b = buf + HALF;
    int lo = 0, hi = -1;
    for (u64 x : g.L) b[++hi] = x;
    int i = hi;
    for (int j = (int)g.R.size() - 2; j >= 0; j--) b[++hi] = g.R[j];
    b[lo - 1] = ~0ull;
    const u64 pause = min(N, m + (1ull << 28));   // look at the clock again
    while (m < pause && lo >= LOW) {
      if (!plain && i == hi && m + 4096 < pause) {
        listhunt::List s{b, lo, hi, i, m, expo};
        listhunt::words(T.data(), s, pause - 4096, LOW);
        lo = s.lo; hi = s.hi; i = s.i; m = s.m; expo = s.expo;
        if (lo < LOW) break;
      }
      const u64 a = b[i];
      if (a & ~2ull) {
        const u64 odd = a & 1, q = a >> 1;
        b[i - 1] += q + 4 - 3 * odd; b[i] = q - 2 + 2 * odd; m++;
        if (i == lo) { expo++; b[--lo - 1] = ~0ull; }
        i = odd ? i - 1 : hi;
      } else if (a == 2 && i == hi && i > lo) {
        b[i - 1] += 5; hi--; i--; m++;
      } else break;
    }
    g.L.assign(b + lo, b + i + 1);
    g.R.clear();
    for (int j = hi; j > i; j--) g.R.push_back(b[j]);
    g.R.push_back(0);
    const double t = now();
    if (t > end || t - last > 60) { last = t; save("running"); if (t > end) return 3; }
  }
  save("limit");
  u64 h = 1469598103934665603ull, mass = 0;
  for (auto* S : {&g.L, &g.R}) { for (u64 x : *S) { h = (h ^ x) * 1099511628211ull; mass += x + 2; } h = (h ^ 77) * 1099511628211ull; }
  printf("m %llu mass %llu hash %016llx exposures %llu L", m, mass, h, expo);
  for (u64 x : g.L) printf(" %llu", x);
  printf(" | R");
  for (int j = (int)g.R.size() - 1; j >= 0; j--) printf(" %llu", g.R[j]);
  puts("");
}
