// Phase-by-phase run of 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA--- (own) and of its twin
// 1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD--- (twin) from the proved reset map, with the tail as a Gray-code counter.
//
// The tail is read as blocks (10)^D s, s in {0,1}, the longest runs of 10 first.  One carry (excursion 0011 A->D 0010,
// then 1010 in front) on blocks 0..: D0 += 1 and block 0 flips its s; a flip 0->1 adds 1 to the next D, a flip 1->0 flips
// the next block.  That holds as long as every block that flips has D even exactly when s = 1 (and D0 >= 1); this
// stays true once it is true, because flips and additions alternate.  So a prefix of j right blocks is a j-bit binary
// counter S (bit i = s of block i), and any number of carries is one addition.  Block j, the first wrong one, is
// reached by the carry that finds S all ones: that carry is run cell by cell (long blocks cut to the same parity).
// Block i has received f(i-1)-f(i) additions since it joined, f(i) = the overflows of the low i bits.
//
// usage: graytail own|twin PHASES [-c FILE SECONDS] [-d DUMP] [-t SECONDS] [-k CAP]
//          run from the machine's own start; -c: checkpoint every SECONDS; -d: write X and the blocks at the end;
//          -t: stop after SECONDS; -k: length to which long blocks are cut (even, default 40)
//        graytail own|twin PHASES -steer RUNS SEED SIZE
//          halting rate: RUNS runs in which X is replaced after phase 4 by a random number of the same parity, below
//          36 + 2 SIZE; with SIZE 0, X grows as it should but gets a random even number below X/2 added
//
// build: g++ -O2 -march=native -o graytail graytail.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <string>
#include <vector>
using namespace std;
typedef vector<unsigned char> Cells;
enum { A, B, C, D, E, F };
static const int WR[6][2] = {{1,0},{0,0},{0,1},{1,0},{0,1},{1,-1}};
static const int MV[6][2] = {{1,-1},{-1,1},{1,-1},{-1,-1},{1,1},{-1,0}};
static const int NX[6][2] = {{B,F},{C,E},{A,D},{B,D},{A,C},{A,-1}};

struct Block { mpz_class d; int s; long base; };     // base: index into Nb of the carry count when it joined
struct Exc { const char *u; int q, q2; const char *v; };
struct Piece { vector<Exc> e; const char *w; };
static const Piece RE = {{{"0010",A,B,"1001"},{"0100",E,C,"0101"},{"0100",E,C,"0101"},{"0011",A,D,"0101"},{"0011",A,D,"0101"}},"1010101010101"};
static const Piece RO = {{{"1001",B,D,"1011"},{"1010",C,A,"1010"},{"1001",B,D,"1011"},{"0011",A,D,"0101"},{"0011",A,D,"0101"}},"101010101"};
static const Piece G  = {{{"0011",A,D,"0010"}},"1010"};
static const Piece E0 = {{{"0011",A,D,"0010"}},"11010"};
static const Piece E1 = {{{"0011",A,D,"0010"},{"0010",A,B,"1010"}},"0101010"};

static vector<Block> T;            // the tail, front block LAST
static long CAP = 40;              // long blocks are cut to CAP or CAP+1
static long phaseNo = 0; static unsigned long long events = 0;
static mpz_class X;

static inline Block &bl(size_t i) { return T[T.size() - 1 - i]; }
static void die(const char *m) { printf("ERROR %s in phase %ld\n", m, phaseNo + 1); fflush(stdout); exit(3); }
struct Halt {};

// piece on cells; 0: done, 1: ran past the exposed cells, 2: halt
static int runPiece(const Piece &p, Cells &t) {
  Cells c; size_t off = 0;
  for (const Exc &x : p.e) {
    int n = strlen(x.u);
    // left neighbours of the head, nearest first
    if (off < (size_t)n) { t.insert(t.begin(), 64, 0); off += 64; }
    size_t st = off - n;
    for (int i = 0; i < n; i++) t[off - 1 - i] = x.u[i] - '0';
    long pos = off, lo = st, hi = t.size(); int q = x.q;
    while (pos >= lo) {
      if (pos >= hi) return 1;
      int a = t[pos]; if (WR[q][a] < 0) return 2;
      t[pos] = WR[q][a]; pos += MV[q][a]; q = NX[q][a];
    }
    if (q != x.q2) die("exit state");
    for (int i = 0; i < n; i++) if (t[st + i] != x.v[i] - '0') die("exit cells");
  }
  t.erase(t.begin(), t.begin() + off);
  size_t n = strlen(p.w); t.insert(t.begin(), n, 0);
  for (size_t i = 0; i < n; i++) t[i] = p.w[i] - '0';
  return 0;
}

// run a piece on the blocks bl(from), ..., with the cells `lead` (blocks of a right prefix) in front.
// Returns false when `lead` did not come back as (2,1) -> (3,0).
static bool apply(const Piece &p, size_t from, bool lead, size_t M) {
  for (;; M *= 2) {
    while (T.size() < from + M + 2) T.insert(T.begin(), 64, Block{0, 0, -1});
    Cells t; vector<mpz_class> off;
    if (lead) { t = {1,0,1,0,1}; }
    for (size_t i = from; i < from + M; i++) {
      Block &b = bl(i); long d;
      if (b.d >= 24) { d = CAP + mpz_odd_p(b.d.get_mpz_t()); off.push_back(b.d - d); }
      else d = b.d.get_si();
      for (long k = 0; k < d; k++) { t.push_back(1); t.push_back(0); }
      t.push_back(b.s);
    }
    int r = runPiece(p, t);
    if (r == 1) continue;
    if (r == 2) throw Halt();
    vector<pair<long,int>> o; long d = 0; int pend = 0;
    for (unsigned char a : t) {
      if (pend) { if (a) { o.push_back({d,1}); d = 0; } else { d++; pend = 0; } }
      else if (a) pend = 1;
      else { o.push_back({d,0}); d = 0; }
    }
    if (pend) { o.push_back({d,1}); d = 0; }
    if (d) bl(from + M).d += d;
    size_t o0 = 0;
    if (lead) { if (o.empty() || o[0].first != 3 || o[0].second != 0) return false; o0 = 1; }
    vector<Block> nw; size_t k = 0;
    for (size_t i = o0; i < o.size(); i++) {
      Block b; b.s = o[i].second; b.base = -1; b.d = o[i].first;
      if (o[i].first >= CAP - 8) {
        if (o[i].first > CAP + 9 || k >= off.size()) die("long blocks do not match");
        b.d += off[k++];
      }
      nw.push_back(b);
    }
    if (k != off.size()) die("long blocks lost");
    // front block last: the prefix bl(0..from-1) sits after the changed part
    size_t end = T.size() - from, beg = end - M;
    size_t same = min<size_t>(M, nw.size());
    for (size_t i = 0; i < same; i++) T[end - 1 - i] = nw[i];
    if (nw.size() < M) T.erase(T.begin() + beg, T.begin() + end - same);
    else if (nw.size() > M) { vector<Block> x(nw.rbegin(), nw.rend() - M); T.insert(T.begin() + beg, x.begin(), x.end()); }
    return true;
  }
}

static vector<mpz_class> Nb;       // carry counts at which blocks joined the right prefix
// additions block i got between carry counts N0 < N1 of this phase, for the counter offset Cc: S = N - Cc
static mpz_class u_, v_, w_;
static inline void prepare(const mpz_class &N0, const mpz_class &N1, const mpz_class &Cc) {
  u_ = N1 - Cc; v_ = N0 - Cc; w_ = N1 - N0;
}
static mpz_class sh_;
static inline int bit(const mpz_class &z, long i) { return mpz_tstbit(z.get_mpz_t(), i); }
static inline int carryInto(long i) { return bit(u_, i) ^ bit(v_, i) ^ bit(w_, i); }
static inline void addInc(Block &b, long i) {
  if (i == 0) { b.d += w_; return; }
  mpz_fdiv_q_2exp(sh_.get_mpz_t(), w_.get_mpz_t(), i);
  int e = bit(w_, i - 1) + carryInto(i - 1) - carryInto(i);
  b.d += sh_; if (e > 0) b.d += (unsigned long)e; else if (e < 0) b.d -= (unsigned long)-e;
}

static void carries(const mpz_class &m) {
  mpz_class N = 0, Cc = 0, need;
  size_t j = 0;                    // the right prefix: blocks 0..j-1, whose signs are S = N - Cc mod 2^j
  size_t lim = mpz_sizeinbase(m.get_mpz_t(), 2) + 3;
  Nb.clear(); Nb.push_back(0);
  mpz_class Scur = 0;              // N - Cc mod 2^j
  while (N < m) {
    // extend the prefix with right blocks
    if (Nb.back() != N) Nb.push_back(N);
    long bi = Nb.size() - 1;
    while (j <= lim) {
      while (T.size() < j + 4) T.insert(T.begin(), 64, Block{0, 0, -1});
      Block &b = bl(j);
      int q = j ? !bit(Scur, j - 1) : 0;
      bool ok = (((mpz_odd_p(b.d.get_mpz_t()) ? 1 : 0) + q) % 2 == 0) == (b.s == 1);
      if (j == 0 && b.d == 0) ok = false;
      if (!ok) break;
      // bit j of Cc such that bit j of N - Cc is s
      if (b.s) mpz_setbit(Scur.get_mpz_t(), j);
      b.base = bi;
      j++;
    }
    // Cc mod 2^j = N - Scur mod 2^j
    Cc = N - Scur; mpz_fdiv_r_2exp(Cc.get_mpz_t(), Cc.get_mpz_t(), j);
    // carries until S is all ones
    need = 0; mpz_setbit(need.get_mpz_t(), j); need -= 1; need -= Scur;
    if (N + need >= m) { N = m; break; }
    N += need + 1; Scur = 0; events++;
    // the carry number N (it brings S to 0 and flips block j): pop the last prefix blocks and run it on them
    size_t pop = 1;
    vector<Block> bak;
    for (;; pop = 2 * pop + 1) {
      size_t nj = j > pop ? j - pop : 0;
      mpz_class Nm = N - 1;
      for (size_t i = nj; i < j; i++) {
        Block &b = bl(i);
        if (b.base < 0) continue;
        prepare(Nb[b.base], Nm, Cc); addInc(b, i); b.base = -1; b.s = 1;   // S is all ones before the carry
      }
      if (apply(G, nj, nj > 0, (j - nj) + 4)) { j = nj; break; }
      if (nj == 0) die("no lead");
    }
    mpz_fdiv_r_2exp(Cc.get_mpz_t(), Cc.get_mpz_t(), j);
  }
  // settle
  long last = -1;
  Scur = N - Cc; mpz_fdiv_r_2exp(Scur.get_mpz_t(), Scur.get_mpz_t(), j);
  for (size_t i = 0; i < j; i++) {
    Block &b = bl(i);
    if (b.base != last) { prepare(Nb[b.base], N, Cc); last = b.base; }
    addInc(b, i); b.base = -1; b.s = bit(Scur, i);
  }
}

static void phase() {
  mpz_class e = X / 2; int r;
  size_t M = 8;
  if (mpz_even_p(X.get_mpz_t())) { apply(RE, 0, false, M); e -= 7; r = 1; }
  else { apply(RO, 0, false, M); e -= 6; r = 3; }
  mpz_class m = e / 2;
  carries(m);
  apply(mpz_even_p(e.get_mpz_t()) ? E0 : E1, 0, false, M);
  X = 3 * X / 2 + r;
}

static const char *T0own = "11010101010101010101011010100101001010001010010100101101100101101101010101010010110";
static const char *T0twin = "110101010101010101010101010101001010101010101010010101011001011010001011011010101010101010101100101101101010";
static void setTail(const string &s) {
  vector<Block> v; long d = 0; int p = 0;
  for (char ch : s) { int a = ch - '0';
    if (p) { if (a) { v.push_back({d,1,-1}); d = 0; } else { d++; p = 0; } }
    else if (a) p = 1; else { v.push_back({d,0,-1}); d = 0; } }
  if (p) { v.push_back({d + 1,0,-1}); } else if (d) v.push_back({d,0,-1});
  T.assign(v.rbegin(), v.rend());
}
static void save(const char *fn) {
  string t = string(fn) + ".tmp"; FILE *f = fopen(t.c_str(), "wb"); if (!f) die("open");
  fprintf(f, "%ld %llu %zu\n", phaseNo, events, T.size());
  if (!mpz_out_raw(f, X.get_mpz_t())) die("write");
  for (Block &b : T) { fputc(b.s, f); if (!mpz_out_raw(f, b.d.get_mpz_t())) die("write"); }
  if (fclose(f)) die("close"); rename(t.c_str(), fn);
}
static bool load(const char *fn) {
  FILE *f = fopen(fn, "rb"); if (!f) return false; size_t n;
  if (fscanf(f, "%ld %llu %zu", &phaseNo, &events, &n) != 3) die("read"); fgetc(f);
  if (!mpz_inp_raw(X.get_mpz_t(), f)) die("read");
  T.resize(n); for (Block &b : T) { b.s = fgetc(f); b.base = -1; if (!mpz_inp_raw(b.d.get_mpz_t(), f)) die("read"); }
  fclose(f); return true;
}
static gmp_randclass rng(gmp_randinit_default);
// the halting rate of runs whose X is random (see the usage)
static void steer(const char *who, const string &tail, mpz_class X0, long phases, long runs, long seed, long size) {
  vector<long> halts(phases); long total = 0, done = 0;
  rng.seed(seed);
  for (long z = 0; z < runs; z++) {
    X = X0; setTail(tail);
    try {
      for (phaseNo = 0; phaseNo < phases; phaseNo++) {
        done++; phase();
        if (size == 0) { mpz_class h = X / 4; X += 2 * mpz_class(rng.get_z_range(h)); }
        else if (phaseNo >= 4) { mpz_class h = size; X = 36 + 2 * mpz_class(rng.get_z_range(h)) + (mpz_odd_p(X.get_mpz_t()) ? 1 : 0); }
      }
    } catch (Halt) { halts[phaseNo]++; total++; }
  }
  printf("%s size %ld: %ld halts in %ld phases (%.2e per phase)", who, size, total, done, (double)total / done);
  if (size == 0) { printf(", by phase:"); for (long h : halts) printf(" %ld", h); }
  printf("\n");
}

int main(int c, char **a) {
  if (c < 3 || (strcmp(a[1], "own") && strcmp(a[1], "twin"))) { fprintf(stderr, "usage: see the top of graytail.cpp\n"); return 2; }
  bool twin = !strcmp(a[1], "twin"); long N = atol(a[2]);
  const char *ck = 0, *dump = 0; double every = 60, limit = 1e18;
  const char *tail = twin ? T0twin : T0own; X = twin ? 52 : 40;
  for (int i = 3; i < c; i++) {
    if (!strcmp(a[i], "-c") && i + 2 < c) { ck = a[++i]; every = atof(a[++i]); }
    else if (!strcmp(a[i], "-d") && i + 1 < c) dump = a[++i];
    else if (!strcmp(a[i], "-t") && i + 1 < c) limit = atof(a[++i]);
    else if (!strcmp(a[i], "-k") && i + 1 < c) { CAP = atol(a[++i]); if (CAP < 40 || CAP % 2) die("CAP must be even, at least 40"); }
    else if (!strcmp(a[i], "-steer") && i + 3 < c) { steer(a[1], tail, X, N, atol(a[i + 1]), atol(a[i + 2]), atol(a[i + 3])); return 0; }
    else { fprintf(stderr, "bad option %s\n", a[i]); return 2; }
  }
  if (!(ck && load(ck))) setTail(tail);
  time_t t0 = time(0), saved = t0, shown = t0;
  while (phaseNo < N) {
    try { phase(); } catch (Halt) { gmp_printf("HALT in phase %ld, X = %Zd before it\n", phaseNo + 1, X.get_mpz_t()); return 10; }
    phaseNo++;
    time_t t = time(0); bool last = phaseNo == N || t - t0 >= limit;
    if (t - shown >= 10 || last) {
      shown = t; size_t mem = 0; for (Block &b : T) mem += sizeof(Block) + 8 * mpz_size(b.d.get_mpz_t());
      printf("phase %ld X %zu bits blocks %zu (%zu MB) carries run cell by cell %llu t %ld\n", phaseNo, mpz_sizeinbase(X.get_mpz_t(), 2), T.size(), mem >> 20, events, (long)(t - t0));
      fflush(stdout);
    }
    if (ck && t - saved >= every) { save(ck); saved = t; }
    if (last) break;
  }
  if (ck) save(ck);
  if (dump) {
    FILE *f = fopen(dump, "w"); if (!f) die("open");
    fprintf(f, "%s\n", X.get_str().c_str());
    size_t z = 0; while (z < T.size() && T[z].d == 0 && !T[z].s) z++;
    for (size_t i = T.size(); i-- > z;) fprintf(f, "%s %d\n", T[i].d.get_str().c_str(), T[i].s);
    fclose(f);
  }
}
