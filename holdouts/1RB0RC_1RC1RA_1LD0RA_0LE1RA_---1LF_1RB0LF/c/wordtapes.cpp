// Made-up tapes: blank left of the head, state F on a 0, then a 0 and a row of words. Counts the ones that halt.
//   g++ -O3 -fopenmp -o wordtapes wordtapes.cpp
//   ./wordtapes all 17 100000 00 101            every row of at most 17 words, 100,000 steps each
//   ./wordtapes random 6000 300000 00 101 1011010    6,000 random rows of 1 to 25 words
#include <bits/stdc++.h>
using namespace std;
int main(int argc, char **v) {
  const char *M = "1RB0RC1RC1RA1LD0RA0LE1RA---1LF1RB0LF"; int nx[12], wr[12], mv[12]; const int W = 80000;
  for (int i = 0; i < 12; i++) { const char *q = M + 3 * i; wr[i] = q[0] == '1'; mv[i] = q[1] == 'R' ? 1 : -1; nx[i] = q[2] == '-' ? -1 : q[2] - 'A'; }
  bool all = !strcmp(v[1], "all"); long K = atol(v[2]), N = atol(v[3]); vector<string> w(v + 4, v + argc); long k = w.size(), total = 0;
  if (all) for (long i = 1, p = k; i <= K; i++, p *= k) total += p; else total = K;
  long halts = 0; string first;
  #pragma omp parallel for schedule(dynamic, 64)
  for (long r = 0; r < total; r++) { string t = "0", name;
    auto add = [&](int j) { t += w[j]; name += " " + w[j]; };
    if (all) { long len = 1, p = k, x = r; while (x >= p) { x -= p; p *= k; len++; } for (long i = 0; i < len; i++, x /= k) add(x % k); }
    else { mt19937 g(r + 1); for (int i = 1 + g() % 25; i > 0; i--) add(g() % k); }
    static thread_local vector<unsigned char> T; T.assign(W, 0); int p = W / 2, s = 5; bool h = false;
    for (size_t i = 0; i < t.size(); i++) T[p + 1 + i] = t[i] - '0';
    for (long n = 0; n < N; n++) { int q = 2 * s + T[p]; if (nx[q] < 0) { h = true; break; } T[p] = wr[q]; p += mv[q]; s = nx[q]; if (p < 5 || p > W - 5) break; }
    if (h) {
      #pragma omp critical
      { halts++; if (first.empty() || name.size() < first.size()) first = name; } } }
  printf("%ld of %ld halt", halts, total); if (halts) printf(", for example%s", first.c_str()); puts("");
}
