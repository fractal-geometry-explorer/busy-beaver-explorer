// front_search K P SECONDS [SEED [THREADS [OLD_STATE|- [NEW_STATE]]]]
// front_search run "0.5 0.2 ..."      run one tape 1^11 WORD to its halt or to the next start
//
// A stronger search than front_windows.cpp for the same question. The rule remembers every K neighbouring blocks and, when P > 0, the first P
// blocks as a whole. It holds the narrow shapes 0.2 (0.3)^8 2.m END and everything that an allowed tape 1^11 WORD (state F on the
// first 1) leads to at its next start. All blocks z.c with c > 12 are one kind. A halt means: no such rule holds the narrow shapes and keeps halts out.
//
// The search remembers which tapes led to each window and mostly tries changed copies of the tapes that led to the rarest ones.
// A state file has one allowed tape per window. It may be loaded with the same or a smaller P and K: what the finer rule must hold, the coarser one must too.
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
struct Seeds {
  atomic<long> hits{0};
  vector<Word> parents;
};
static vector<unique_ptr<Seeds>> seeds;  // per window: how often it appeared in a next tape, some words that lead to it
static mutex seedm;
static int P = 0;  // the first P blocks are remembered as a whole (0: not)
static Codes beginning(const Codes &c) {
  Codes k{-2};
  k.insert(k.end(), c.begin(), c.begin() + min<size_t>(P + 1, c.size()));
  return k;
}
static bool all_known(const Codes &c) {
  if (P && !id.count(beginning(c))) return false;
  for (size_t i = 0; i + K <= c.size(); i++)
    if (!id.count(Codes(c.begin() + i, c.begin() + i + K))) return false;
  return true;
}
static void add(const Codes &c) {
  if (P && !id.count(beginning(c))) {
    Codes w = beginning(c);
    id[w] = windows.size();
    windows.push_back(make_unique<Window>());
    w.erase(w.begin());
    windows.back()->w = w;
    windows.back()->after = Codes(c.begin() + w.size(), c.end());
  }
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
  bool pre = P && windows[b]->w[0] == 0;  // nothing goes in front of a beginning
  for (int i = pre ? 0 : g() % 5; i > 0; i--) {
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
    auto it = by_start.find(Codes(windows[cur]->w.end() - (K - 1), windows[cur]->w.end()));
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
static thread_local Codes next_codes;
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
    next_codes = c;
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

// a changed copy of a word that leads to a rare window, allowed by the rule
static Word mutate(mt19937_64 &g) {
  Word a, b;
  {
    lock_guard<mutex> l(seedm);
    int n = seeds.size();
    auto pick = [&](int rounds) {
      int best = -1;
      for (int i = 0; i < rounds; i++) {
        int x = g() % n;
        if (seeds[x]->parents.empty()) continue;
        if (best < 0 || seeds[x]->hits < seeds[best]->hits) best = x;
      }
      return best;
    };
    int x = pick(g() % 2 ? 200 : 20), y = pick(5);
    if (x < 0 || y < 0) return {};
    seeds[x]->hits++;
    a = seeds[x]->parents[g() % seeds[x]->parents.size()];
    b = seeds[y]->parents[g() % seeds[y]->parents.size()];
  }
  static const int zs[] = {0, 0, 2};
  static const int cs0[] = {1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13};
  shared_lock<shared_mutex> l(rule);
  int want = 1 + g() % 3, done = 0;
  for (int tries = 0; tries < 300 && done < want; tries++) {
    Word w = a;
    int k = g() % 6, i = g() % w.size();
    Block r = {zs[g() % 3], cs0[g() % 11]};
    if (r.second == 13) r.second += g() % 5 + (g() % 4 == 0 ? 5 * (g() % 6) : 0);
    if (k == 0) w[i] = r;
    else if (k == 1) w.insert(w.begin() + i, r);
    else if (k == 2) { if (w.size() > 2) w.erase(w.begin() + i); }
    else if (k == 3) { // another length of a long block
      if (w[i].second < 13) continue;
      w[i].second = 13 + g() % 5 + (g() % 3 == 0 ? 5 * (g() % 6) : 0);
    } else if (k == 4) { // two letters
      Block q = {zs[g() % 3], cs0[g() % 11]};
      w[i] = r; if (g() % 2) w.insert(w.begin() + i, q); else if (i) w[i - 1] = q;
    } else { // tail of another word behind a common place
      int j = g() % b.size();
      Word v(w.begin(), w.begin() + i);
      v.insert(v.end(), b.begin() + j, b.end());
      if (v.size() > 40) continue;
      w = v;
    }
    if (w.empty() || !all_known(codes(w))) continue;
    a = w;
    done++;
  }
  return a;
}
static void note(const Word &w, mt19937_64 &g) { // record the windows of the next tape
  if (next_codes.empty()) return;
  vector<int> ws;
  {
    shared_lock<shared_mutex> l(rule);
    if (P) ws.push_back(id.at(beginning(next_codes)));
    for (size_t i = 0; i + K <= next_codes.size(); i++) ws.push_back(id.at(Codes(next_codes.begin() + i, next_codes.begin() + i + K)));
  }
  lock_guard<mutex> l(seedm);
  while (seeds.size() < windows.size()) seeds.push_back(make_unique<Seeds>());
  for (int x : ws) {
    seeds[x]->hits++;
    auto &p = seeds[x]->parents;
    if (p.size() < 12) p.push_back(w);
    else if (g() % 8 == 0) { auto &o = p[g() % 12]; if (w.size() <= o.size() + 1) o = w; }
  }
}

static void load(const char *name) {
  FILE *f = fopen(name, "r");
  if (!f) return perror(name), exit(2);
  vector<char> buf(1 << 20);
  while (fgets(buf.data(), buf.size(), f)) {
    Codes c;
    char *e;
    for (char *q = buf.data();; q = e) {
      long v = strtol(q, &e, 10);
      if (e == q) break;
      c.push_back(v);
    }
    add(c);
  }
  fclose(f);
}
static void save(const char *name) {
  FILE *f = fopen(name, "w");
  if (!f) return perror(name), exit(2);
  for (auto &x : windows) {
    for (auto *v : {&x->before, &x->w, &x->after})
      for (int a : *v) fprintf(f, "%d ", a);
    fprintf(f, "\n");
  }
  fclose(f);
}

int main(int argc, char **argv) {
  bool one = argc == 3 && !strcmp(argv[1], "run");
  if (!one && argc < 4) return fprintf(stderr, "usage: front_search K P SECONDS [SEED [THREADS [OLD_STATE|- [NEW_STATE]]]]\n"), 2;
  for (int i = 0; i < 12; i++) {
    const char *x = MACHINE + (i / 2) * 7 + 3 * (i % 2);
    wr[i] = x[0] == '1';
    dir[i] = x[1] == 'R' ? 1 : -1;
    nxt[i] = x[2] == '-' ? -1 : x[2] - 'A';
  }
  if (one) {
    K = 2;
    Word w;
    int z, c, used;
    for (const char *q = argv[2]; sscanf(q, " %d.%d%n", &z, &c, &used) == 2; q += used) w.push_back({z, c});
    vector<char> tape(2 * HALF, 0);
    test(w, tape);
    if (!halted) printf("next start reached\n");
    return 0;
  }
  K = atoi(argv[1]);
  P = atoi(argv[2]);
  double seconds = atof(argv[3]);
  int seed = argc > 4 ? atoi(argv[4]) : 1, nt = argc > 5 ? atoi(argv[5]) : 4;
  const vector<Word> ends = {{{0, 3}, {0, 12}, {0, 3}, {2, 2}}, {{0, 2}, {0, 2}, {2, 2}, {2, 2}, {0, 3}, {2, 2}}, {{2, 7}, {0, 3}, {2, 2}}};
  for (auto &e : ends) {
    Word w{{0, 2}};
    w.insert(w.end(), 8, {0, 3});
    w.push_back({2, LONG});
    w.insert(w.end(), e.begin(), e.end());
    add(codes(w));
  }
  if (argc > 6 && strcmp(argv[6], "-")) load(argv[6]);
  printf("start: %zu windows\n", windows.size());
  auto t0 = chrono::steady_clock::now();
  auto now = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  vector<thread> th;
  for (int q = 0; q < nt; q++)
    th.emplace_back([&, q] {
      vector<char> tape(2 * HALF, 0);
      mt19937_64 g(seed * 100 + q);
      double show_at = 15;
      while (!halted && now() < seconds) {
        Word w;
        if (now() > seconds * 0.05 + 2 && g() % 8) w = mutate(g);
        if (w.empty()) {
          w = random_word(g);
          shared_lock<shared_mutex> l(rule);
          if (!all_known(codes(w))) continue;
        }
        next_codes.clear();
        test(w, tape);
        if (!halted) note(w, g);
        if (q == 0 && now() > show_at) {
          shared_lock<shared_mutex> l(rule);
          printf("%.0f s: %ld tapes, %zu windows\n", now(), (long)words, windows.size());
          fflush(stdout);
          show_at *= 1.4;
        }
      }
    });
  for (auto &x : th) x.join();
  printf("%s: %zu windows, %ld tapes, %ld whose next word is too short for a window, %ld cut off, %.0f s\n", halted ? "halt" : "no halt", windows.size(), (long)words, (long)odd, (long)cut, now());
  if (argc > 7) save(argv[7]);
}
