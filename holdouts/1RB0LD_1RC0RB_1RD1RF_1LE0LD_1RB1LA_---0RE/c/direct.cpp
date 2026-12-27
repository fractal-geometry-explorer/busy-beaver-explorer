// Runs the machine itself and prints the signals crossing the cut between cells 9 and 10, and the right half
// (as 4-cell words) each time the left half switches from E to B.  The output has the form of `game ... 1`.
// usage: direct MACHINE steps
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
int main(int argc, char** argv) {
  const char* m = argv[1];
  long steps = atof(argv[2]);
  int tab[12];
  for (int q = 0; q < 6; q++)
    for (int b = 0; b < 2; b++) {
      const char* p = m + 7 * q + 3 * b;
      tab[2 * q + b] = p[0] == '-' ? -1 : (p[0] - '0') | (p[1] == 'R') << 1 | (p[2] - 'A') << 2;
    }
  const int Z = 1 << 22;
  vector<unsigned char> t(2 * Z);
  int h = Z, s = 0, cut = Z + 10, round = -1;
  long count = 0;
  char prev = 'E';
  for (long n = 0; n < steps; n++) {
    int e = tab[2 * s + t[h]];
    if (e < 0) return printf("halt at %ld\n", n), 0;
    t[h] = e & 1;
    h += (e & 2) - 1;
    s = e >> 2;
    if (n < 150000) continue;
    if (h == cut - 1 && !(e & 2) && s != 3) printf("unexpected reply %c at %ld\n", 'A' + s, n);
    if (h != cut || !(e & 2)) continue;
    char c = 'A' + s;
    if (c != 'B' && c != 'E') printf("unexpected signal %c at %ld\n", c, n);
    if (c != prev) {
      fprintf(stderr, "%c*%ld\n", prev, count);
      count = 0;
      if (c == 'B' && ++round > 0) {
        int hi = 2 * Z - 1;
        while (!t[hi]) hi--;
        string out, last;
        long rep = 0;
        auto flush = [&] {
          if (rep) out += last + (rep > 1 ? "^" + to_string(rep) : "") + " ";
        };
        for (int i = cut; i <= hi; i += 4) {
          string w;
          for (int k = 0; k < 4; k++) w += char('0' + t[i + k]);
          if (w == last) rep++;
          else { flush(); last = w; rep = 1; }
        }
        flush();
        printf("%d %s\n", round - 1, out.c_str());
        fflush(stdout);
      }
    }
    prev = c;
    count++;
  }
}
