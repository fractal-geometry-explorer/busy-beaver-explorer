// Is a tape end safe for every tape further in?
//
// usage: sealed MACHINE END(L|R)        g++ -O2 -std=c++17
//
// Runs the machine 5*10^7 steps from blank tape. Whenever the head leaves the last C cells at END, those cells and the state are kept
// (up to 400 different ones). Then everything further in is replaced by 4 to 63 random cells and blank tape, and the machine runs on for up to
// 200,000 steps. Prints, for each C, the number of tries and of halts on a never-visited cell at END, and the first tape that halts (cells from END
// inward, the head on the first cell after the bar, moving on in the state given). One halt shows that these C cells alone do not protect the end.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;

int W[6][2], D[6][2], N[6][2];

int main(int argc, char** argv) {
  if (argc < 3) return 1;
  string t = argv[1];
  for (int s = 0; s < 6; s++)
    for (int b = 0; b < 2; b++) {
      const char* p = &t[s * 7 + b * 3];
      if (p[0] == '-') { N[s][b] = -1; continue; }
      W[s][b] = p[0] - '0', D[s][b] = p[1] == 'R' ? 1 : -1, N[s][b] = p[2] - 'A';
      if (argv[2][0] == 'R') D[s][b] *= -1;  // the end looked at is always on the left
    }
  mt19937_64 rnd(7);
  const ll Z = 1 << 26, M = 200000, TRIES = 4000;
  for (int C : {16, 64, 256}) {
    vector<unsigned char> tape(2 * Z), u(2 * M + 4096);
    vector<pair<string, int>> ends;
    set<pair<string, int>> known;
    ll h = Z, mn = Z;
    int q = 0;
    bool in = true;
    for (ll i = 0; i < 50000000 && ends.size() < 400; i++) {
      int b = tape[h];
      tape[h] = W[q][b], h += D[q][b], q = N[q][b], mn = min(mn, h);
      if (in && h >= mn + C) {
        in = false;
        pair<string, int> x{string(tape.begin() + mn, tape.begin() + mn + C), q};
        if (i > 2500000 && known.insert(x).second) ends.push_back(x);
      } else if (!in && h < mn + C) in = true;
    }
    ll halts = 0;
    string first;
    for (ll n = 0; n < TRIES && !ends.empty(); n++) {
      auto& x = ends[n % ends.size()];
      int len = 4 + rnd() % 60;
      fill(u.begin(), u.end(), 0);
      string shown;
      for (int i = 0; i < C; i++) u[M + i] = x.first[i], shown += char('0' + x.first[i]);
      shown += '|';
      for (int i = 0; i < len; i++) u[M + C + i] = rnd() & 1, shown += char('0' + u[M + C + i]);
      ll p = M + C, m = M;
      int s = x.second;
      for (int k = 0; k < M; k++) {
        int b = u[p];
        if (N[s][b] < 0) {
          if (p <= m && k && u[p] == 0) {
            halts++;
            if (first.empty()) first = shown + " " + char('A' + x.second) + " " + to_string(k);
          }
          break;
        }
        u[p] = W[s][b], p += D[s][b], s = N[s][b];
        m = min(m, p);
        if (p < 2 || p > 2 * M + 4090) break;
      }
    }
    printf("%s %s %d ends %zu tries %lld halts %lld %s\n", argv[1], argv[2], C, ends.size(), ends.empty() ? 0 : TRIES, halts, first.c_str());
  }
}
