// front_windows K SECONDS MAXLEN [SEED [THREADS]]
//
// The smallest rule of the kind "every K neighbouring blocks have been seen" for the tapes 1^11 WORD, head in state F on
// the first 1. WORD is a list of blocks z.c = 0 0^z 1^(c+3); the front 1^11 and the end of the tape count as neighbours too.
// All blocks z.c with c > 12 are one kind. The rule starts from the narrow shapes 0.2 (0.3)^8 2.m END with the three ends. Each
// tape it allows is run, cell by cell, to the next tape 1^11 WORD, and the K-neighbour windows of that tape are added. So every
// window is forced, and a halt means: no rule of this kind holds the narrow shapes, is closed, and keeps halts out.
//
// First SECONDS of random words, more often through rarely tried windows, then all words of K-1, K, ..., MAXLEN blocks,
// starting again one length lower whenever a window is added. Long blocks have c = 13..17 there (sometimes more at random).
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <random>
#include <set>
#include <shared_mutex>
#include <string>
#include <thread>
#include <vector>
using namespace std;

typedef pair<int, int> Block;  // (z, c)
typedef vector<Block> Word;
typedef vector<int> Codes;  // 0 = front, -1 = end, else 100 z + min(c, 13) + 1

static const char *MACHINE = "1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB";
static int wr[12], dir[12], nxt[12];  // index 2 * state + cell; nxt = -1 halts
static const int LONG = 13, F = 5, HALF = 1 << 23;
static const long STEP_CAP = 100000000;

struct Window {
  Codes w, before, after;  // before + w + after is a word seen with this window
  atomic<long> tests{0};
};
static int K;
static vector<unique_ptr<Window>> windows;
static map<Codes, int> id;
static map<Codes, vector<int>> by_start, by_end;  // by the first / last K - 1 codes
static shared_mutex rule;
static atomic<bool> halted{false};
static atomic<long> words{0}, odd{0}, cut{0};

static int kind(int c) { return min(c, LONG); }
static Codes codes(const Word &w) {
  Codes c{0};
  for (auto &b : w) c.push_back(100 * b.first + kind(b.second) + 1);
  c.push_back(-1);
  return c;
}
static string show(const Word &w) {
  string s = "1^11";
  for (auto &b : w) s += " " + to_string(b.first) + "." + to_string(b.second);
  return s;
}
static bool all_known(const Codes &c) {
  for (size_t i = 0; i + K <= c.size(); i++)
    if (!id.count(Codes(c.begin() + i, c.begin() + i + K))) return false;
  return true;
}
static void add(const Codes &c) {
  for (size_t i = 0; i + K <= c.size(); i++) {
    Codes w(c.begin() + i, c.begin() + i + K);
    if (id.count(w)) continue;
    int n = windows.size();
    id[w] = n;
    by_start[Codes(w.begin(), w.end() - 1)].push_back(n);
    by_end[Codes(w.begin() + 1, w.end())].push_back(n);
    windows.push_back(make_unique<Window>());
    windows.back()->w = w;
    windows.back()->before = Codes(c.begin(), c.begin() + i);
    windows.back()->after = Codes(c.begin() + i + K, c.end());
  }
}

// a random allowed word through a window that was tried rarely
static Word random_word(mt19937_64 &g) {
  shared_lock<shared_mutex> l(rule);
  int n = windows.size(), b = g() % n;
  for (int i = 0; i < 12; i++) {
    int a = g() % n;
    if (windows[a]->tests < windows[b]->tests) b = a;
  }
  windows[b]->tests++;
  Codes left, c;
  int cur = b;
  for (int i = g() % 5; i > 0; i--) {
    auto it = by_end.find(Codes(windows[cur]->w.begin(), windows[cur]->w.end() - 1));
    if (it == by_end.end()) break;
    cur = it->second[g() % it->second.size()];
    left.push_back(windows[cur]->w[0]);
  }
  c = windows[cur]->before;
  c.insert(c.end(), left.rbegin(), left.rend());
  c.insert(c.end(), windows[b]->w.begin(), windows[b]->w.end());
  cur = b;
  for (int i = g() % 5; i > 0; i--) {
    auto it = by_start.find(Codes(windows[cur]->w.begin() + 1, windows[cur]->w.end()));
    if (it == by_start.end()) break;
    cur = it->second[g() % it->second.size()];
    c.push_back(windows[cur]->w.back());
  }
  c.insert(c.end(), windows[cur]->after.begin(), windows[cur]->after.end());
  Word w;
  for (size_t i = 1; i + 1 < c.size(); i++) {
    int z = (c[i] - 1) / 100, k = (c[i] - 1) % 100;
    if (k == LONG) k += g() % 5 + (g() % 4 == 0 ? 5 * (g() % 6) : 0);
    w.push_back({z, k});
  }
  return w;
}

// run one word to the next tape 1^11 WORD and add the windows of that tape
static void test(const Word &w, vector<char> &t) {
  words++;
  int start = HALF, p = start, lo = start, hi;
  for (int i = 0; i < 11; i++) t[p++] = 1;
  for (auto &b : w) {
    p += 1 + b.first;
    for (int i = 0; i < b.second + 3; i++) t[p++] = 1;
  }
  hi = p - 1;
  p = start;
  int s = F;
  for (long n = 0;;) {
    int k = 2 * s + t[p];
    if (nxt[k] < 0) {
      if (!halted.exchange(true)) printf("HALT %s after %ld steps, %zu windows\n", show(w).c_str(), n, windows.size());
      break;
    }
    t[p] = wr[k];
    lo = min(lo, p);
    hi = max(hi, p);
    p += dir[k];
    s = nxt[k];
    n++;
    if (n >= STEP_CAP || p < 4 || p > 2 * HALF - 4) {
      cut++;
      break;
    }
    if (s != F || !t[p] || memchr(&t[lo], 1, max(0, p - lo))) continue;
    int e = p;
    while (t[e] && e - p < 12) e++;
    if (e - p != 11) continue;
    int last = hi;
    while (!t[last]) last--;
    Word v;
    bool good = true;
    for (int i = e; i <= last;) {
      int z = -1, c = -3;
      while (!t[i]) i++, z++;
      while (i <= last && t[i]) i++, c++;
      if (c < 0) good = false;
      v.push_back({z, c});
    }
    if (!good || (int)v.size() + 2 < K) {
      odd++;
      break;
    }
    Codes c = codes(v);
    bool known;
    {
      shared_lock<shared_mutex> l(rule);
      known = all_known(c);
    }
    if (!known) {
      unique_lock<shared_mutex> l(rule);
      add(c);
    }
    break;
  }
  memset(&t[lo], 0, hi - lo + 1);
}

// all allowed words of n blocks, n bytes each
static vector<uint8_t> all_words(int n) {
  vector<uint8_t> out;
  Word w;
  auto each = [&](int code, function<void()> f) {
    int z = (code - 1) / 100, k = (code - 1) % 100;
    for (int c = k; c < (k == LONG ? LONG + 5 : k + 1); c++) {
      w.push_back({z, c});
      f();
      w.pop_back();
    }
  };
  function<void(const Codes &)> go = [&](const Codes &tail) {
    auto it = by_start.find(tail);
    if (it == by_start.end()) return;
    for (int a : it->second) {
      int x = windows[a]->w.back();
      if (x < 0) {
        if ((int)w.size() == n)
          for (auto &b : w) out.push_back(b.first * 40 + b.second);
      } else if ((int)w.size() < n) {
        Codes next(tail.begin() + 1, tail.end());
        next.push_back(x);
        each(x, [&] { go(next); });
      }
    }
  };
  for (auto &x : by_start) {
    const Codes &f = x.first;
    if (f[0] != 0) continue;
    function<void(size_t)> first = [&](size_t i) {
      if (i == f.size()) go(f);
      else each(f[i], [&] { first(i + 1); });
    };
    first(1);
  }
  return out;
}

int main(int argc, char **argv) {
  if (argc < 4) return fprintf(stderr, "usage: front_windows K SECONDS MAXLEN [SEED [THREADS]]\n"), 2;
  K = atoi(argv[1]);
  double seconds = atof(argv[2]);
  int maxlen = atoi(argv[3]), seed = argc > 4 ? atoi(argv[4]) : 1, nt = argc > 5 ? atoi(argv[5]) : 4;
  for (int i = 0; i < 12; i++) {
    const char *x = MACHINE + (i / 2) * 7 + 3 * (i % 2);
    wr[i] = x[0] == '1';
    dir[i] = x[1] == 'R' ? 1 : -1;
    nxt[i] = x[2] == '-' ? -1 : x[2] - 'A';
  }
  const vector<Word> ends = {{{0, 3}, {0, 12}, {0, 3}, {2, 2}}, {{0, 2}, {0, 2}, {2, 2}, {2, 2}, {0, 3}, {2, 2}}, {{2, 7}, {0, 3}, {2, 2}}};
  for (auto &e : ends) {
    Word w{{0, 2}};
    w.insert(w.end(), 8, {0, 3});
    w.push_back({2, LONG});
    w.insert(w.end(), e.begin(), e.end());
    add(codes(w));
  }
  printf("start: %zu windows\n", windows.size());
  auto t0 = chrono::steady_clock::now();
  auto now = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  auto parallel = [&](function<void(int, vector<char> &)> f) {
    vector<thread> th;
    for (int q = 0; q < nt; q++)
      th.emplace_back([&, q] {
        vector<char> tape(2 * HALF, 0);
        f(q, tape);
      });
    for (auto &x : th) x.join();
  };
  parallel([&](int q, vector<char> &tape) {
    mt19937_64 g(seed * 100 + q);
    while (!halted && now() < seconds) test(random_word(g), tape);
  });
  printf("random: %ld words, %zu windows\n", (long)words, windows.size());
  for (int n = max(1, K - 1); n <= maxlen && !halted;) {
    size_t before = windows.size();
    vector<uint8_t> all = all_words(n);
    size_t count = all.size() / n;
    atomic<size_t> next{0};
    parallel([&](int, vector<char> &tape) {
      for (size_t i; !halted && (i = next++) < count;) {
        size_t j = (unsigned __int128)i * 2654435761u % count * n;  // mixed order
        if (count % 2654435761u == 0) j = i * n;
        Word w;
        for (int k = 0; k < n; k++) w.push_back({all[j + k] / 40, all[j + k] % 40});
        test(w, tape);
      }
    });
    if (!halted) printf("all %zu words of %d blocks: %zu -> %zu windows, %.0f s\n", count, n, before, windows.size(), now());
    fflush(stdout);
    n = windows.size() == before ? n + 1 : max(max(1, K - 1), n - 1);
  }
  printf("%s: %zu windows, %ld words, %ld without a usable next tape, %ld cut off\n", halted ? "halt" : "no halt", windows.size(), (long)words, (long)odd, (long)cut);
}
