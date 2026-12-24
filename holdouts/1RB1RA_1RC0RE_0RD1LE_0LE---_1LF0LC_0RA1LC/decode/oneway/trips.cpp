// Fast trips of the stack model (py/stack.py, pass_map) with the word kept as a stack, head side on top.
//   g++ -O2 -std=c++17 -pthread -o trips trips.cpp
//   ./trips births N R        N trips from blank tape; at every birth (c = 5) the run list, first R runs:
//                             numbers are copies of 1 3, | is a wall 1 4, <..> any other entries
//   ./trips words 134 L T     every word c M with c = 1..5 and at most L entries M from the given ones, T trips each
//   ./trips check             reads "c m1m2.. T" lines on stdin, prints the word after T trips (for tests)
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <thread>
#include <vector>
using std::string;

struct Word {
  std::vector<unsigned char> st;  // entries of M, last = nearest the head
  int c = 0;
  std::vector<int> a, out;

  int get(size_t i) const { return i < st.size() ? st[st.size() - 1 - i] : 0; }

  void block(int x, int &pend) {  // what the way back writes for a run entry x
    if (x == 1) { pend += 3; return; }
    size_t s = out.size();
    if (x % 2) out.push_back(2), out.insert(out.end(), (x - 3) / 2, 1);
    else out.insert(out.end(), x / 2, 1);
    out[s] += pend;
    pend = 2;
  }

  bool trip() {  // false = the machine halts in this trip
    a.assign(1, c); out.clear();
    size_t i = 0, used;
    for (; get(i) == 1; i += 2) a.push_back(get(i + 1) + 1);
    int t = get(i), keep = -1, tail[2], nt = 0;
    if (t >= 2) { tail[0] = 1; tail[1] = t - 2; nt = 2; used = i + 1; }
    else if (get(i + 1) >= 1) { keep = get(i + 1); a.back() += 3; used = i + 2; }
    else if (get(i + 2) == 0) { tail[0] = 1; nt = 1; a.back()++; used = i + 3; }
    else return false;
    int pend = 0;
    for (int x : a) block(x, pend);
    if (keep >= 0) out.push_back(keep);
    for (int q = 0; q < nt; q++) out.push_back(tail[q] + (q ? 0 : pend));
    st.resize(used < st.size() ? st.size() - used : 0);
    for (size_t q = out.size(); q-- > 1;) if (out[q] || !st.empty()) st.push_back(out[q]);
    c = out[0];
    return true;
  }

  void set(int c0, const string &w) {
    c = c0; st.clear();
    for (size_t k = w.size(); k-- > 0;) if (w[k] != '0' || !st.empty()) st.push_back(w[k] - '0');
  }

  string runs(int most) const {
    string s, other; int n = 0; long run = 0;
    auto flush = [&] {
      if (run) s += " " + std::to_string(run), run = 0, n++;
      if (!other.empty()) s += "<" + other + ">", other.clear();
    };
    for (size_t i = 0; i < st.size() && n < most;) {
      bool pair = get(i) == 1 && (get(i + 1) == 3 || get(i + 1) == 4);
      if (!pair) { if (run) flush(); other += char('0' + get(i++)); continue; }
      if (!other.empty()) flush();
      if (get(i + 1) == 3) run++;
      else flush(), s += "|";
      i += 2;
    }
    flush();
    return s;
  }
};

static void births(long N, int most) {
  Word w; w.set(2, "13");  // the first trip start of the blank-tape run
  for (long t = 0; t < N; t++) {
    if (w.c == 5) printf("%ld len=%zu%s\n", t, w.st.size(), w.runs(most).c_str());
    if (!w.trip()) { printf("HALT at trip %ld\n", t); return; }
  }
}

static void words(const string &al, int L, long T) {
  for (int n = 0; n <= L; n++) {
    long N = 1;
    for (int i = 0; i < n; i++) N *= al.size();
    std::atomic<long> next(0), halts(0);
    std::vector<std::thread> th;
    for (int q = 0; q < 4; q++) th.emplace_back([&] {
      Word w;
      for (long v; (v = next++) < N;) {
        string m(n, 0); long x = v;
        for (char &ch : m) ch = al[x % al.size()], x /= al.size();
        for (int c = 1; c <= 5; c++) {
          w.set(c, m);
          for (long t = 0; t < T; t++) if (!w.trip()) { if (!halts++) printf("  halts: %d %s\n", c, m.c_str()); break; }
        }
      }
    });
    for (auto &t : th) t.join();
    printf("entries %d words %ld halts %ld\n", n, 5 * N, (long)halts); fflush(stdout);
  }
}

int main(int ac, char **av) {
  string what = ac > 1 ? av[1] : "";
  if (what == "births" && ac == 4) births(atol(av[2]), atoi(av[3]));
  else if (what == "words" && ac == 5) words(av[2], atoi(av[3]), atol(av[4]));
  else if (what == "check") {
    int c; char m[1000]; long T;
    while (scanf("%d %999s %ld", &c, m, &T) == 3) {
      Word w; w.set(c, m); bool ok = true;
      while (T-- > 0 && (ok = w.trip())) {}
      if (!ok) { puts("HALT"); continue; }
      printf("%d", w.c); for (size_t i = 0; i < w.st.size(); i++) printf(" %d", w.get(i)); puts("");
    }
  } else { fprintf(stderr, "usage: see the top of trips.cpp\n"); return 2; }
}
