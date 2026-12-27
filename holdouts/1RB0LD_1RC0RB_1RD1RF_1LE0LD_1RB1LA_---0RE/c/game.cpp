// The reduced game of 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE.
//
// The tape is cut between cells 9 and 10.  From step 150,000 on the left half is a clock: whenever the head comes
// back in state D it sends the head out again in state B or E, N_j times B and then 3 N_j times E, with
// N_j = 256 * 2^j in round j.  This program keeps only the right half, as run-length coded 4-cell words, and plays
// whole rounds.  Three shortcuts make a round cheap:
//   * the first BLOCK words are a base-3 counter (0011, 0001, 0111 = 0, 1, 2; lowest digit first) and B adds 1;
//   * a carry out of the block acts on 0110^5 1100^n as "add 2" to a base-3 counter written two cells to the right;
//   * once the words repeat under E with only the long runs growing or shrinking, whole periods are skipped.
// Runs that grow without bound are written as "inf" from round 92 on; they are never used up.
//
// usage: game MACHINE rounds [print_every] [block] [first_N] [first_E]
//   The machine itself is block = 31, first_N = 256, first_E = 245 (the defaults).  Other values play variants.
//   print_every = 0 prints only the rounds after which the period has changed.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

typedef __int128 Int;
const Int INF = (Int)1 << 120;
const int SHORT = 20;  // runs below this length are part of the state
const int B = 1, D = 3, E = 4;
const int DIGIT[3] = {0b0011, 0b0001, 0b0111};

struct Pass { char side; int state, word; };
Pass pass_[2][6][16];  // [entered from the right?][state][word]

int write_[6][2], move_[6][2], next_[6][2];

void load(const char* m) {
  for (int q = 0; q < 6; q++)
    for (int b = 0; b < 2; b++) {
      const char* p = m + 7 * q + 3 * b;
      next_[q][b] = p[0] == '-' ? -1 : p[2] - 'A';
      write_[q][b] = p[0] - '0';
      move_[q][b] = p[1] == 'R' ? 1 : -1;
    }
  for (int side = 0; side < 2; side++)
    for (int q = 0; q < 6; q++)
      for (int w = 0; w < 16; w++) {
        int c[4], h = side ? 3 : 0, s = q, n = 0;
        for (int i = 0; i < 4; i++) c[i] = w >> (3 - i) & 1;
        char out = 0;
        while (h >= 0 && h < 4 && !out) {
          int b = c[h];
          if (next_[s][b] < 0) out = 'H';
          else if (++n > 10000) out = 'T';
          else { c[h] = write_[s][b]; h += move_[s][b]; s = next_[s][b]; }
        }
        if (!out) out = h < 0 ? 'L' : 'R';
        pass_[side][q][w] = {out, s, c[0] << 3 | c[1] << 2 | c[2] << 1 | c[3]};
      }
}

struct Run { int word; Int count; };
typedef vector<Run> Tape;  // the last entry is next to the cut

void push(Tape& t, int word, Int count) {
  if (!t.empty() && t.back().word == word) t.back().count += count;
  else t.push_back({word, count});
}

void drop(Tape& t) {
  if (t.back().count == 1) t.pop_back();
  else t.back().count -= 1;
}

// One signal: the head enters at the cut in the given state.  Returns the state it comes back in, or -1 for a halt.
int signal(Tape& right, int state) {
  static Tape left;
  left.clear();
  bool from_right = false;
  while (true) {
    Tape &from = from_right ? left : right, &to = from_right ? right : left;
    if (from.empty()) {
      if (from_right) break;
      from.push_back({0, 1});
    }
    Run x = from.back();
    Pass r = pass_[from_right][state][x.word];
    if (r.side == 'H' || r.side == 'T') return -1;
    bool through = (r.side == 'L') == from_right;
    if (through && r.state == state) {
      from.pop_back();
      push(to, r.word, x.count);
    } else {
      drop(from);
      push(through ? to : from, r.word, 1);
      if (!through) from_right = !from_right;
    }
    state = r.state;
  }
  size_t blank = 0;
  while (blank < right.size() && right[blank].word == 0) blank++;
  right.erase(right.begin(), right.begin() + blank);
  return state;
}

string text(const Tape& t) {
  string out;
  for (int i = (int)t.size() - 1; i >= 0; i--) {
    for (int k = 3; k >= 0; k--) out += char('0' + (t[i].word >> k & 1));
    char b[40] = "";
    if (t[i].count > INF / 2) snprintf(b, sizeof b, "^(inf)");
    else if (t[i].count > 1000000) snprintf(b, sizeof b, "^(2^%.2f)", log2((double)t[i].count));
    else if (t[i].count > 1) snprintf(b, sizeof b, "^%lld", (long long)t[i].count);
    out += string(b) + " ";
  }
  return out;
}

// The right half of the real tape when the clock first sends E after step 150,000.
Tape real_start() {
  const int Z = 1 << 16, cut = Z + 10;
  vector<char> t(2 * Z);
  int h = Z, s = 0, hi = Z;
  for (long n = 0;; n++) {
    int b = t[h];
    if (n >= 150000 && move_[s][b] == 1 && h == cut - 1 && next_[s][b] == E) break;
    t[h] = write_[s][b];
    h += move_[s][b];
    s = next_[s][b];
    hi = max(hi, h);
  }
  while (!t[hi]) hi--;
  Tape f;
  for (int i = cut; i <= hi; i += 4) push(f, t[i] << 3 | t[i + 1] << 2 | t[i + 2] << 1 | t[i + 3], 1);
  reverse(f.begin(), f.end());
  return f;
}

typedef vector<int> Ternary;  // lowest digit first

void twice(Ternary& d) {
  int carry = 0;
  for (int& x : d) { int y = 2 * x + carry; x = y % 3; carry = y / 3; }
  if (carry) d.push_back(carry);
}

bool zero(const Ternary& d) { return all_of(d.begin(), d.end(), [](int x) { return x == 0; }); }

void minus_one(Ternary& d) {
  for (int& x : d) {
    if (x) { x--; return; }
    x = 2;
  }
}

[[noreturn]] void stop(int round, const char* what, const Tape& t) {
  printf("round %d: %s   %s\n", round, what, text(t).c_str());
  exit(0);
}

// K carries out of the block.
void carries(Tape& t, Ternary K, int round) {
  auto regular = [&] {
    int n = t.size();
    return n >= 2 && t[n - 1].word == 0b0110 && t[n - 1].count == 5 && t[n - 2].word == 0b1100 && t[n - 2].count > 4000;
  };
  for (long n = 0; !zero(K) && !regular(); n++) {
    minus_one(K);
    int s = signal(t, B);
    if (s < 0) stop(round, "HALT during B", {});
    if (s != D) stop(round, "irregular reply during B", t);
    if (n > 5000000) stop(round, "gave up during B", t);
  }
  if (zero(K)) return;
  twice(K);
  while (!K.back()) K.pop_back();
  string bits = "11";
  for (int x : K)
    for (int k = 3; k >= 0; k--) bits += char('0' + (DIGIT[x] >> k & 1));
  bits += "00";
  int m = bits.size() / 4;
  t.pop_back();
  if (t.back().count < m + 50) stop(round, "the second block is full", t);
  if (t.back().count < INF / 2) t.back().count -= m;
  for (int i = m - 1; i >= 0; i--) push(t, stoi(bits.substr(4 * i, 4), nullptr, 2), 1);
  push(t, 0b0110, 5);
}

// 3 * first * 2^e modulo p
Int total_mod(long long first, int e, Int p) {
  Int r = (Int)3 * (first % (long long)p) % p, two = 2 % p;
  for (; e; e >>= 1, two = two * two % p)
    if (e & 1) r = r * two % p;
  return r;
}

// 3 * first * 2^e signals E.  Returns the period found, 0 if none was needed.
Int wipe(Tape& t, long long first, int e, int round) {
  bool big = e >= 80;
  Int total = big ? INF : (Int)3 * first << e, i = 0, period = 0;
  unordered_map<string, pair<Int, vector<Int>>> seen;
  auto send = [&] {
    int s = signal(t, E);
    if (s < 0) stop(round, "HALT during E", {});
    if (s != D) stop(round, "irregular reply during E", t);
  };
  for (long n = 0; big || i < total; n++) {
    if (n > 40000000) stop(round, "gave up during E", t);
    if (t.size() <= 70) {
      string key;
      for (Run& x : t) { key += char(x.word); key += char(x.count < SHORT ? (int)x.count : 127); }
      auto it = seen.find(key);
      if (it != seen.end()) {
        period = i - it->second.first;
        vector<Int> change(t.size());
        Int all = big ? INF : (total - i) / period, q = all;
        for (size_t a = 0; a < t.size(); a++) {
          change[a] = t[a].count - it->second.second[a];
          if (change[a] < 0) q = min(q, (t[a].count - SHORT - 10) / -change[a] - 1);
        }
        if (q > 0 && q == all && big) {
          Int rest = ((total_mod(first, e, period) - i) % period + period) % period;
          for (size_t a = 0; a < t.size(); a++)
            if (change[a] > 0) t[a].count = INF;
          for (; rest > 0; rest--) send();
          return period;
        }
        if (q > 0) {
          for (size_t a = 0; a < t.size(); a++) t[a].count += q * change[a];
          i += q * period;
          seen.clear();
          continue;
        }
      }
      vector<Int> counts;
      for (Run& x : t) counts.push_back(x.count);
      seen[key] = {i, counts};
    }
    send();
    i++;
    if (t[0].count > INF / 2) t[0].count = INF;
  }
  return period;
}

int main(int argc, char** argv) {
  auto arg = [&](int i, long long other) { return argc > i ? atoll(argv[i]) : other; };
  load(argv[1]);
  long long rounds = arg(2, 100), every = arg(3, 1), block = arg(4, 31), first = arg(5, 256), pre = arg(6, 245);
  Tape t = real_start();
  t.back().count -= 31 - block;
  for (int i = 0; i < pre; i++)
    if (signal(t, E) != D) stop(-1, "irregular start", t);
  Ternary N;
  for (long long n = first; n; n /= 3) N.push_back(n % 3);
  Int last = -1;
  for (int j = 0; j < rounds; j++, twice(N)) {
    if (t.back().word != DIGIT[0] || t.back().count != block) stop(j, "the block was not wiped", t);
    t.pop_back();
    carries(t, Ternary(N.begin() + min<size_t>(block, N.size()), N.end()), j);
    for (int i = block - 1; i >= 0; i--) push(t, DIGIT[i < (int)N.size() ? N[i] : 0], 1);
    Int period = wipe(t, first, j, j);
    if ((every && j % every == 0) || period != last || j == rounds - 1) {
      printf("%d %s  period %lld\n", j, text(t).c_str(), (long long)period);
      fflush(stdout);
    }
    last = period;
  }
}
