// C++ port of acc6.py (RLE simulation + uniform-run crossing + count_maxQ jumps, tops D2/TLone/D1).
// usage: sim TM MAXMACRO [flags]   flags: m (MAX lines), r (RESTART lines), n (n-change lines)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <algorithm>
#include <cmath>
using namespace std;

struct Big { // nonnegative bigint, base 2^32
  vector<uint32_t> d; // little endian, no leading zeros
  Big() {}
  Big(uint64_t v) { while (v) { d.push_back((uint32_t)v); v >>= 32; } }
  bool zero() const { return d.empty(); }
  bool small() const { return d.size() <= 1; }
  uint64_t lo() const { uint64_t v = 0; if (d.size() > 0) v = d[0]; if (d.size() > 1) v |= (uint64_t)d[1] << 32; return v; }
  bool fits64() const { return d.size() <= 2; }
  void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); }
};
static int cmp(const Big &a, const Big &b) {
  if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
  for (int i = (int)a.d.size() - 1; i >= 0; i--) if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
  return 0;
}
static Big add(const Big &a, const Big &b) {
  Big r; size_t n = max(a.d.size(), b.d.size()); r.d.resize(n + 1); uint64_t c = 0;
  for (size_t i = 0; i < n; i++) { uint64_t s = c; if (i < a.d.size()) s += a.d[i]; if (i < b.d.size()) s += b.d[i]; r.d[i] = (uint32_t)s; c = s >> 32; }
  r.d[n] = (uint32_t)c; r.trim(); return r;
}
static Big sub(const Big &a, const Big &b) { // a >= b
  Big r; r.d.resize(a.d.size()); int64_t c = 0;
  for (size_t i = 0; i < a.d.size(); i++) { int64_t s = (int64_t)a.d[i] - c - (i < b.d.size() ? (int64_t)b.d[i] : 0); if (s < 0) { s += (1LL << 32); c = 1; } else c = 0; r.d[i] = (uint32_t)s; }
  r.trim(); return r;
}
static Big mulsmall(const Big &a, uint32_t m) {
  Big r; r.d.resize(a.d.size() + 1); uint64_t c = 0;
  for (size_t i = 0; i < a.d.size(); i++) { uint64_t s = (uint64_t)a.d[i] * m + c; r.d[i] = (uint32_t)s; c = s >> 32; }
  r.d[a.d.size()] = (uint32_t)c; r.trim(); return r;
}
static Big divsmall(const Big &a, uint32_t m, uint32_t *rem = nullptr) {
  Big r; r.d.resize(a.d.size()); uint64_t c = 0;
  for (int i = (int)a.d.size() - 1; i >= 0; i--) { uint64_t s = (c << 32) | a.d[i]; r.d[i] = (uint32_t)(s / m); c = s % m; }
  if (rem) *rem = (uint32_t)c; r.trim(); return r;
}
static Big pow4(int k) { Big r(1); r.d.assign(k / 16 + 1, 0); r.d[k / 16] = 1u << (2 * (k % 16)); r.trim(); return r; }
static string tostr_dec(const Big &a) {
  if (a.zero()) return "0";
  string s; Big x = a; while (!x.zero()) { uint32_t r; x = divsmall(x, 1000000000u, &r); char buf[16]; if (x.zero()) snprintf(buf, 16, "%u", r); else snprintf(buf, 16, "%09u", r); s = string(buf) + s; }
  return s;
}
// Numbers beyond 64 bits are written compactly: "P<e>+<k>" / "P<e>-<k>" for 2^e +- k (k < 2^31), otherwise "0x<hex>".
static string tostr(const Big &a) {
  size_t n = a.d.size();
  if (n <= 2) return tostr_dec(a);
  uint32_t top = a.d[n - 1]; char buf[64];
  if ((top & (top - 1)) == 0 && a.d[0] < (1u << 31)) {
    bool ok = true; for (size_t i = 1; i + 1 < n; i++) if (a.d[i] != 0) { ok = false; break; }
    if (ok) { snprintf(buf, 64, "P%zu+%u", 32 * (n - 1) + (size_t)__builtin_ctz(top), a.d[0]); return buf; }
  }
  if ((((uint64_t)top + 1) & (uint64_t)top) == 0 && a.d[0] >= (1u << 31)) {
    bool ok = true; for (size_t i = 1; i + 1 < n; i++) if (a.d[i] != 0xFFFFFFFFu) { ok = false; break; }
    if (ok) { snprintf(buf, 64, "P%zu-%llu", 32 * (n - 1) + (size_t)__builtin_popcount(top), (unsigned long long)(4294967296ULL - a.d[0])); return buf; }
  }
  string s2 = "0x"; snprintf(buf, 64, "%x", top); s2 += buf; s2.reserve(8 * n + 12);
  for (size_t i = n - 1; i-- > 0;) { snprintf(buf, 64, "%08x", a.d[i]); s2 += buf; }
  return s2;
}
static Big parsenum(const char *s, const char *e) {
  if (s < e && *s == 'P') {
    char *q; unsigned long ex = strtoul(s + 1, &q, 10); char sg = *q; unsigned long long k = strtoull(q + 1, 0, 10);
    Big r; r.d.assign(ex / 32 + 1, 0); r.d[ex / 32] = 1u << (ex % 32);
    return sg == '-' ? sub(r, Big(k)) : add(r, Big(k));
  }
  if (e - s > 2 && s[0] == '0' && s[1] == 'x') {
    Big r; const char *p = e;
    while (p > s + 2) { const char *q = p - 8 < s + 2 ? s + 2 : p - 8; uint32_t w = 0; for (const char *t = q; t < p; t++) { char c = *t; w = w * 16 + (c <= '9' ? c - '0' : (c | 32) - 'a' + 10); } r.d.push_back(w); p = q; }
    r.trim(); return r;
  }
  Big b(0); for (const char *p = s; p < e; p++) { b = mulsmall(b, 10); b = add(b, Big((uint64_t)(*p - '0'))); } return b;
}
static double log2b(const Big &a) { if (a.zero()) return -1; double v = 0; int n = a.d.size(); v = a.d[n - 1]; if (n > 1) v = v * 4294967296.0 + a.d[n - 2]; return log2(v) + 32.0 * (n > 1 ? n - 2 : n - 1); }
static string fm(const Big &a) { if (a.fits64() && a.lo() < 1000000) return tostr(a); char b[32]; snprintf(b, 32, "~2^%.2f", log2b(a)); return b; }

// run: symbol + count. Most counts small: keep uint64 fast path + Big when needed.
// 16 bytes a run (a merge tape has hundreds of millions): a count below 2^62 in place, a larger one behind a pointer.
struct Run {
  uint64_t c : 63; uint64_t sym : 1; Big *Bp;
  Run() : c(0), sym(0), Bp(nullptr) {}
  Run(const Run &o) : c(o.c), sym(o.sym), Bp(o.Bp ? new Big(*o.Bp) : nullptr) {}
  Run(Run &&o) noexcept : c(o.c), sym(o.sym), Bp(o.Bp) { o.Bp = nullptr; }
  Run &operator=(const Run &o) { if (this != &o) { delete Bp; c = o.c; sym = o.sym; Bp = o.Bp ? new Big(*o.Bp) : nullptr; } return *this; }
  Run &operator=(Run &&o) noexcept { if (this != &o) { delete Bp; c = o.c; sym = o.sym; Bp = o.Bp; o.Bp = nullptr; } return *this; }
  ~Run() { delete Bp; }
  bool isbig() const { return Bp != nullptr; }
  void setB(const Big &b) { if (Bp) *Bp = b; else Bp = new Big(b); c = 0; }
  void clearB() { delete Bp; Bp = nullptr; }
};
static bool rgt(const Run &r, uint64_t v) { return r.isbig() || r.c > v; }

bool EXACT = false;
int T_w[6][2], T_d[6][2], T_q[6][2]; bool T_h[6][2];
vector<Run> Lt, Rt; int h = 0, st = 0;
// Deepest run of each side that was ever read (index from the far end; -1: the blank beyond the given tape). Runs
// below these indices had no influence on the run, so a caller may replace them by stand-ins. Written to stderr
// at exit as "TOUCH <L index> <R index>".
static long minLi = 1L << 60, minRi = 1L << 60;
static inline void touched(const vector<Run> &S) { long ix = (long)S.size() - 1; long &m = (&S == &Lt) ? minLi : minRi; if (ix < m) m = ix; }
static void print_touch() { fprintf(stderr, "TOUCH %ld %ld\n", minLi, minRi); }
uint64_t jumps = 0, macro = 0;

static void pushn(vector<Run> &S, int sym, uint64_t n) {
  if (n == 0) return;
  if (!S.empty() && S.back().sym == sym) { Run &t = S.back(); if (t.isbig()) *t.Bp = add(*t.Bp, Big(n)); else { if (t.c > (1ULL << 61) || n > (1ULL << 61)) { t.setB(add(Big(t.c), Big(n))); } else t.c += n; } }
  else { Run r; r.sym = sym; r.c = n; S.push_back(std::move(r)); }
}
static void pushB(vector<Run> &S, int sym, const Big &n) {
  if (n.zero()) return;
  if (n.fits64() && n.lo() < (1ULL << 61)) { pushn(S, sym, n.lo()); return; }
  if (!S.empty() && S.back().sym == sym) { Run &t = S.back(); Big cur = t.isbig() ? *t.Bp : Big(t.c); t.setB(add(cur, n)); }
  else { Run r; r.sym = sym; r.setB(n); S.push_back(std::move(r)); }
}
static int pop1(vector<Run> &S) {
  touched(S);
  if (S.empty()) return 0;
  Run &t = S.back(); int sym = t.sym;
  if (t.isbig()) { *t.Bp = sub(*t.Bp, Big(1)); if (t.Bp->fits64() && t.Bp->lo() < (1ULL << 61)) { t.c = t.Bp->lo(); t.clearB(); } }
  else t.c--;
  if (!t.isbig() && t.c == 0) S.pop_back();
  return sym;
}
static Big cnt(const Run &r) { return r.isbig() ? *r.Bp : Big(r.c); }

// digit encodings: Rl d = (a,b) ones read outward from head
static int ABd(uint64_t a, uint64_t b) { // returns digit -1..3 or 99
  if (a == 3 && b == 2) return -1; if (a == 2 && b == 2) return 0; if (a == 3 && b == 3) return 1; if (a == 2 && b == 3) return 2; if (a == 3 && b == 4) return 3; return 99;
}
static const int RLa[5] = {3, 2, 3, 2, 3}, RLb[5] = {2, 2, 3, 3, 4}; // index d+1
static const int CL[5] = {7, 6, 8, 7, 9};

struct Parse { vector<int> word; int d0; char tp; int zi; };
static int g_pi;
static bool parse_rect0(Parse &P) {
  int &i = g_pi; i = (int)Lt.size() - 1;
  if (i < 0 || Lt[i].sym != 1 || Lt[i].isbig() || Lt[i].c != 1) return false; i--;
  if (i < 0 || Lt[i].sym != 0 || Lt[i].isbig() || Lt[i].c != 1) return false; i--;
  static vector<uint64_t> ones; ones.clear();
  while (true) {
    if (i < 0 || Lt[i].sym != 1 || Lt[i].isbig() || Lt[i].c > 4) return false;
    ones.push_back(Lt[i].c); i--;
    if (i < 0 || Lt[i].sym != 0) return false;
    if (rgt(Lt[i], 1)) break;
    i--;
    if (ones.size() > 200000000) return false;
  }
  size_t nb;
  if (ones.size() % 2 == 1) { if (ones.back() != 3) return false; P.tp = 'L'; nb = ones.size() - 1; }
  else {
    uint64_t a = ones[ones.size() - 2], b = ones[ones.size() - 1];
    if (a == 2 && b == 3) P.tp = '2'; else if (a == 3 && b == 3) P.tp = '1'; else return false;
    nb = ones.size() - 2;
  }
  if (nb == 0) return false;
  vector<int> dig; dig.reserve(nb / 2);
  for (size_t j = 0; j < nb; j += 2) { int d = ABd(ones[j], ones[j + 1]); if (d == 99) return false; dig.push_back(d); }
  P.d0 = dig[0]; P.word.assign(dig.rbegin(), dig.rend() - 1); // top first, excluding d0
  P.zi = i; return true;
}
static bool parse_rect(Parse &P) { bool r = parse_rect0(P); long ix = g_pi < 0 ? -1 : g_pi; if (ix < minLi) minLi = ix; return r; }
static bool ok_scan(const vector<int> &w, size_t from, int lowc) {
  bool s = false;
  for (size_t j = from; j <= w.size(); j++) {
    int d = (j == w.size()) ? lowc : w[j];
    if (d == 2) continue;
    if (d == 3) { if (s) s = false; else return false; }
    else s = true;
  }
  return true;
}
static bool try_jump() {
  Parse P; if (!parse_rect(P)) return false;
  if (P.d0 == -1) return false;
  if (h != 0) return false;
  // zeros available from head (head cell is 0): z = 1 + R top zero run; infinite if R empty or only zeros
  bool zinf = false; Big z; touched(Rt);
  if (Rt.empty()) zinf = true;
  else if (Rt.back().sym == 0) { if (Rt.size() == 1) zinf = true; else z = add(Big(1), cnt(Rt.back())); }
  else z = Big(1);
  int n = P.word.size();
  int lowc = (P.d0 == 2 || P.d0 == 3) ? 3 : P.d0;
  // prefix check for 3 in Q: first index of a 3
  int first3 = n; for (int j = 0; j < n; j++) if (P.word[j] == 3) { first3 = j; break; }
  // Tables for all suffixes at once (one pass each; scanning per Lw made a jump quadratic in the digit count):
  // okv[q] = ok_scan(word, q, lowc); nx[q] = first index j >= q whose digit differs from the maximum pattern
  // (2 above the lowest digit, 1 at the lowest), n + 1 if none.
  static vector<char> okv; static vector<int> nx; okv.assign(n + 2, 1); nx.assign(n + 2, n + 1);
  {
    bool f0 = true, f1 = true;
    for (int j = n; j >= 0; j--) {
      int d = (j == n) ? lowc : P.word[j];
      if (d == 3) { bool g1 = f0; f0 = false; f1 = g1; } else if (d != 2) { f0 = f1; }
      okv[j] = f0;
      int dd = (j == n) ? P.d0 : P.word[j];
      nx[j] = (dd != ((j == n) ? 1 : 2)) ? j : nx[j + 1];
    }
  }
  long zbits = 0; if (!zinf && !z.zero()) { uint32_t top = z.d.back(); zbits = 32L * (z.d.size() - 1) + (32 - __builtin_clz(top)); }
  for (int Lw = n; Lw >= 0; Lw--) {
    int qlen = n - Lw; if (qlen > first3) break; // Q must not contain 3; Q grows as Lw decreases
    if (!okv[qlen]) continue;
    // k = sum over positions of (pattern digit - digit) * 4^pos; its sign and size follow from the leading difference,
    // at position p: the lower positions sum to less than 4^p in absolute value, and k >= (2/3) 4^p - 1 when positive.
    {
      int jn = nx[qlen];
      if (jn > n) continue;                                   // k = 0
      int dd = (jn == n) ? P.d0 : P.word[jn]; int e = ((jn == n) ? 1 : 2) - dd; long p = n - jn;
      if (e < 0) continue;                                    // k < 0
      if (!zinf && p >= 2 && 2 * p >= zbits) continue;        // 2k >= 4^p > z
    }
    // k = (2*4^(Lw+1)-5)/3 - wv(ws+[d0])
    Big Pp(0), Nn(0); // wv = Pp - Nn
    // wv computed by Horner over ws + [d0]
    {
      // base 4 digits packed straight into the limbs (a digit by digit Horner sum is quadratic in the digit count)
      Big pos(0), ngt(0); int nd = n - qlen + 1; pos.d.assign(nd / 16 + 1, 0); ngt.d.assign(nd / 16 + 1, 0);
      for (int j = qlen; j <= n; j++) {
        int d = (j == n) ? P.d0 : P.word[j]; int pl = n - j;
        if (d > 0) pos.d[pl / 16] |= (uint32_t)d << (2 * (pl % 16)); else if (d < 0) ngt.d[pl / 16] |= 1u << (2 * (pl % 16));
      }
      pos.trim(); ngt.trim();
      Pp = pos; Nn = ngt;
    }
    Big num = sub(mulsmall(pow4(Lw + 1), 2), Big(5)); uint32_t rem; Big third = divsmall(num, 3, &rem);
    Big Tt = add(third, Nn);
    if (cmp(Tt, Pp) <= 0) continue;
    Big k = sub(Tt, Pp);
    Big twok = mulsmall(k, 2);
    if (!zinf && cmp(twok, z) > 0) continue;
    // N = sum cl(ws+[d0]) + 2k - (7Lw + 8)
    uint64_t cls = 0; for (int j = qlen; j <= n; j++) { int d = (j == n) ? P.d0 : P.word[j]; cls += CL[d + 1]; }
    Big Nb = add(Big(cls), twok); Nb = sub(Nb, Big(7ULL * Lw + 8));
    // rebuild L
    Big zl = sub(cnt(Lt[P.zi]), Big(2));
    Lt.resize(P.zi);
    pushB(Lt, 0, zl); pushB(Lt, 1, Nb); pushn(Lt, 0, 2);
    if (P.tp == 'L') pushn(Lt, 1, 3);
    else if (P.tp == '2') { pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 2); }
    else { pushn(Lt, 1, 3); pushn(Lt, 0, 1); pushn(Lt, 1, 3); }
    vector<int> nw(P.word.begin(), P.word.begin() + qlen); for (int j = 0; j < Lw; j++) nw.push_back(2); nw.push_back(1);
    for (int d : nw) { pushn(Lt, 0, 1); pushn(Lt, 1, RLb[d + 1]); pushn(Lt, 0, 1); pushn(Lt, 1, RLa[d + 1]); }
    pushn(Lt, 0, 1); pushn(Lt, 1, 1);
    // consume 2k zeros from head
    Big rm = sub(twok, Big(1));
    if (!Rt.empty()) {
      if (Rt.back().sym == 0) { Big c = cnt(Rt.back()); Rt.pop_back(); Big left = sub(c, rm); if (!left.zero()) pushB(Rt, 0, left); }
      else { if (!rm.zero()) { fprintf(stderr, "jump zero mismatch\n"); exit(1); } }
    }
    h = pop1(Rt);
    jumps++;
    return true;
  }
  return false;
}

static void print_side(const vector<Run> &S, bool rev, int maxr) {
  int n = S.size();
  for (int k = 0; k < n && k < maxr; k++) { const Run &r = rev ? S[n - 1 - k] : S[k]; Big c = cnt(r); printf(" %d^%s", r.sym, EXACT ? tostr(c).c_str() : fm(c).c_str()); }
  if (n > maxr) printf(" ...(%d runs)", n);
}


static void save_side(FILE *f, const vector<Run> &S) { fprintf(f, "%zu", S.size()); for (auto &r : S) fprintf(f, " %d^%s", r.sym, tostr(cnt(r)).c_str()); fprintf(f, "\n"); }
static Big bigdec(const char *s, const char *e) { return parsenum(s, e); }
static bool load_side(FILE *f, vector<Run> &S) { size_t n; if (fscanf(f, "%zu", &n) != 1) return false; S.clear(); static string tok; for (size_t i = 0; i < n; i++) { int ch; while ((ch = getc(f)) == ' ' || ch == '\n') {} if (ch == EOF) return false; tok.clear(); while (ch != EOF && ch != ' ' && ch != '\n') { tok += (char)ch; ch = getc(f); } const char *buf = tok.c_str(); int sym = buf[0] - '0'; Run r; r.sym = sym; Big b = bigdec(buf + 2, buf + tok.size()); if (b.fits64() && b.lo() < (1ULL << 61) && b.d.size() <= 2) { r.c = b.lo(); } else { r.setB(b); } S.push_back(std::move(r)); } return true; }
int main(int argc, char **argv) {
  atexit(print_touch);
  const char *tm = argv[1]; uint64_t MAXM = strtoull(argv[2], 0, 10); const char *flags = argc > 3 ? argv[3] : "mrn";
  bool fM = strchr(flags, 'm'), fR = strchr(flags, 'r'), fN = strchr(flags, 'n'); EXACT = strchr(flags, 'x');
  for (int q = 0; q < 6; q++) for (int b = 0; b < 2; b++) {
    const char *x = tm + q * 7 + b * 3;
    if (x[0] == '-') { T_h[q][b] = true; continue; }
    T_h[q][b] = false; T_w[q][b] = x[0] - '0'; T_d[q][b] = x[1] == 'R' ? 1 : -1; T_q[q][b] = x[2] - 'A';
  }
  int lastn = -1; size_t lastdeb = 0; bool havelast = false;
  if (argc > 4) { // init: argv[4] = L runs "1^3 0^1 ..." (outer to inner), argv[5] = R runs (near to far), state C, head reads first R sym
    auto arg=[&](const char*a){ string s; if(a[0]=='@'){ FILE*f=fopen(a+1,"r"); if(!f){ fprintf(stderr,"cannot open %s\n",a+1); exit(9);} char buf[65536]; size_t k; while((k=fread(buf,1,sizeof buf,f))>0) s.append(buf,k); fclose(f); while(!s.empty()&&(s.back()=='\n'||s.back()==' ')) s.pop_back(); } else s=a; return s; };
    // tokens "sym^count": L is pushed outer to inner as read; R (near to far) is pushed from its last token back
    auto tokens=[&](const string&s, vector<pair<uint64_t,uint32_t>>&v){ const char*b=s.c_str(),*p=b; while(*p){ while(*p==' ')p++; if(!*p)break; const char*q=p; while(*p&&*p!=' ')p++; v.push_back({(uint64_t)(q-b),(uint32_t)(p-q)}); } };
    { string sL=arg(argv[4]); { size_t nt=0; for(char ch: sL) nt+=ch=='^'; Lt.reserve(nt+nt/8+(1<<20)); } /* no doubling of a multi-gigabyte array */ const char*p=sL.c_str(); while(*p){ while(*p==' ')p++; if(!*p)break; int sym=*p-'0'; const char*q=p+2; while(*p&&*p!=' ')p++; pushB(Lt,sym,parsenum(q,p)); } }
    { string sR=argc>5?arg(argv[5]):string(); vector<pair<uint64_t,uint32_t>> R; tokens(sR,R); const char*b=sR.c_str();
      for(long i=(long)R.size()-1;i>=0;i--){ const char*q=b+R[i].first; pushB(Rt,q[0]-'0',parsenum(q+2,q+R[i].second)); } }
    st=getenv("SIM_ST")?atoi(getenv("SIM_ST")):2; h=pop1(Rt); havelast=true; lastdeb=strchr(flags,'P')?0:6;
  }
  const char *CK = getenv("SIM_CKPT"); uint64_t CKE = getenv("SIM_CKPT_EVERY") ? strtoull(getenv("SIM_CKPT_EVERY"), 0, 10) : 300000000ULL; uint64_t nextck = 0;
  if (CK) { FILE *f = fopen(CK, "r"); if (f) { unsigned long long a, b; int c, d, e, g, hl; if (fscanf(f, "%llu %llu %d %d %d %d %d", &a, &b, &c, &d, &e, &g, &hl) == 7 && load_side(f, Lt) && load_side(f, Rt)) { macro = a; jumps = b; st = c; h = d; lastn = e; lastdeb = g; havelast = hl; fprintf(stderr, "resumed at macro %llu\n", a); } else { fprintf(stderr, "bad checkpoint\n"); return 9; } fclose(f); } nextck = macro + CKE; }
  while (macro < MAXM) {
    if (CK && macro >= nextck) { string tmp = string(CK) + ".tmp"; FILE *f = fopen(tmp.c_str(), "w"); fprintf(f, "%llu %llu %d %d %d %d %d\n", (unsigned long long)macro, (unsigned long long)jumps, st, h, lastn, (int)lastdeb, (int)havelast); save_side(f, Lt); save_side(f, Rt); fclose(f); rename(tmp.c_str(), CK); nextck = macro + CKE; }
    macro++;
    if (st == 2 && h == 0) {
      size_t before = jumps;
      if (try_jump()) {
        Parse P; if (parse_rect(P)) {
          int n = P.word.size() + 1; int zi = P.zi; size_t deb = zi >= 1 ? zi - 1 : 0;
          Big wall = (zi >= 1 && Lt[zi - 1].sym == 1) ? cnt(Lt[zi - 1]) : Big(0);
          bool ismax = P.d0 == 1; for (int d : P.word) if (d != 2) ismax = false;
          if (fR && deb == 6 && havelast && lastdeb != 6) { printf("RESTART %llu n %d st %d h %d L:", (unsigned long long)macro, n, st, h); print_side(Lt, false, 40); printf(" R:"); print_side(Rt, true, 1000000); printf("\n");  if (strchr(flags,'1')) return 0; }
          if (fM && n >= 7 && ismax) printf("MAX macro %llu jumps %llu n=%d tp=%c wall=%s deb=%zu\n", (unsigned long long)macro, (unsigned long long)jumps, n, P.tp, fm(wall).c_str(), deb);
          if (fN && n != lastn) { printf("N macro %llu n=%d tp=%c wall=%s deb=%zu digits=", (unsigned long long)macro, n, P.tp, fm(wall).c_str(), deb); printf("%c", "m0123"[P.d0 + 1]); for (int j = P.word.size() - 1; j >= 0; j--) printf("%c", "m0123"[P.word[j] + 1]); printf("\n"); }
          if (strchr(flags,'G')) { printf("G %llu tp=%c n=%d wall=%s TRAIL:", (unsigned long long)macro, P.tp, n, tostr(wall).c_str()); std::vector<Run> tr(Lt.begin(), Lt.begin() + (zi>=1? zi-1:0)); print_side(tr, false, 1000000); printf(" R:"); print_side(Rt, true, 1000000); printf("\n"); }
          if (strchr(flags,'T') && P.tp != 'L') { printf("TDIG %llu tp=%c n=%d wall=%s dig=", (unsigned long long)macro, P.tp, n, tostr(wall).c_str()); printf("%c", "m0123"[P.d0 + 1]); for (int j = P.word.size() - 1; j >= 0; j--) printf("%c", "m0123"[P.word[j] + 1]); printf(" L:"); print_side(Lt, false, 100000000); printf(" R:"); print_side(Rt, true, 100000000); printf("\n"); return 0; }
          if (strchr(flags,'J')) { Big pos(0); { uint64_t acc = 0; for (auto &r: Lt) { if (r.isbig()) pos = add(pos, *r.Bp); else { acc += r.c; if (acc > (1ULL << 62)) { pos = add(pos, Big(acc)); acc = 0; } } } pos = add(pos, Big(acc)); } /* small counts summed apart: adding each to the huge total was quadratic */ printf("J %llu pos %s n=%d tp=%c wall=%s deb=%zu dig=", (unsigned long long)macro, tostr(pos).c_str(), n, P.tp, EXACT?tostr(wall).c_str():fm(wall).c_str(), deb); printf("%c", "m0123"[P.d0 + 1]); for (int j = P.word.size() - 1; j >= 0; j--) printf("%c", "m0123"[P.word[j] + 1]); printf(" R:"); print_side(Rt, true, 8); if (strchr(flags,'F')) { printf(" FULL L:"); print_side(Lt, false, 100000000); printf(" R:"); print_side(Rt, true, 100000000); } printf("\n"); if (strchr(flags,'S') && P.tp=='L' && Rt.empty()) return 0; }
          lastn = n; lastdeb = deb; havelast = true;
          fflush(stdout);
        }
        (void)before; continue;
      }
    }
    if (T_h[st][h]) { printf("HALT macro %llu\n", (unsigned long long)macro); return 0; }
    int w = T_w[st][h], d = T_d[st][h], nq = T_q[st][h];
    if (nq == st) {
      vector<Run> &src = d == 1 ? Rt : Lt; vector<Run> &dst = d == 1 ? Lt : Rt;
      touched(src);
      if (!src.empty() && src.back().sym == h) {
        Run &t = src.back();
        if (!t.isbig() && t.c < (1ULL << 61)) { uint64_t c = t.c + 1; src.pop_back(); pushn(dst, w, c); }
        else { Big c = add(Big(1), cnt(t)); src.pop_back(); pushB(dst, w, c); }
      } else if (src.empty() && h == 0) { printf("runaway macro %llu\n", (unsigned long long)macro); return 0; }
      else pushn(dst, w, 1);
      h = pop1(src); continue;
    }
    if (d == 1) { pushn(Lt, w, 1); h = pop1(Rt); } else { pushn(Rt, w, 1); h = pop1(Lt); }
    st = nq;
  }
  printf("end macro %llu jumps %llu\n", (unsigned long long)macro, (unsigned long long)jumps);
}
