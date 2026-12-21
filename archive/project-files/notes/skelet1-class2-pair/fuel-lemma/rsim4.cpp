// Untrimmed abstract run R of 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- from checkpoint 5000 (port of fastabs + absm),
// aligned with the Lean visible events (ev.txt: arrivals-1 and kind per event), reporting TM10 quantities of the
// hidden digits (the bottom mh digits) at the start of each event.
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <cmath>
using namespace std;
enum Ty { D, M, Y, I };
struct It { Ty t; int k; mpz_class u, v; };  // Y: n in u
typedef vector<It> L;
static It dig(int k, const mpz_class& u, const mpz_class& v) { It x; x.t = D; x.k = k; x.u = u; x.v = v; return x; }
static It mk(Ty t) { It x; x.t = t; x.k = 0; return x; }
struct Os { mpz_class x, y; };  // passed d1(x+1, y+1) as in absm (x=u-1, y=v-1)
static void die(const char* s) { fprintf(stderr, "ERR %s\n", s); exit(3); }
// Oout(os, A): LSB-first digits
static L Oout(const vector<Os>& os, const mpz_class& A) {
  L out; out.push_back(dig(1, os[0].y + 1, A));
  mpz_class u = os[0].x + 1;
  for (size_t i = 1; i < os.size(); i++) { out.push_back(dig(0, os[i].y, u)); u = os[i].x + 1; }
  out.push_back(dig(0, 0, u));
  return out;
}
static bool isd(const L& it, long i) { return i >= 0 && it[i].t == D; }
static L ins(L P) {
  if (P.empty()) { P.push_back(dig(1, 1, 1)); return P; }
  It x = P.back(); P.pop_back();
  if (x.t == M) { P.push_back(dig(0, 0, 1)); return P; }
  if (x.t == Y) { P.push_back(dig(1, x.u, 1)); return P; }
  if (x.t == D && x.v >= 1) { P.push_back(dig(x.k, x.u, x.v - 1)); P.push_back(mk(M)); return P; }
  die("ins"); return P;
}
static string rule;
static void step(L& it, mpz_class& a, mpz_class& b) {
  long i = (long)it.size() - 1; vector<Os> os;
  while (isd(it, i) && it[i].k == 1 && it[i].u >= 2 && it[i].v >= 1) { os.push_back({it[i].u - 1, it[i].v - 1}); i--; }
  if (isd(it, i) && it[i].k == 0 && it[i].v >= 1) {
    mpz_class u = it[i].u, v = it[i].v;
    L res(it.begin(), it.begin() + i);
    if (v - 1 == 0) {
      if (!os.empty()) {
        for (long q = (long)os.size() - 1; q >= 0; q--) res.push_back(dig(0, os[q].x + 1, os[q].y));
        It& r0 = res[i]; r0.u += u + 1;
        a += 1; b += 2; rule = "drop";
      } else { a += 1 + u + 1; b += 2; rule = "drop-a"; }
      it.swap(res); return;
    }
    res.push_back(dig(1, u + 1, v - 1));
    for (long q = (long)os.size() - 1; q >= 0; q--) res.push_back(dig(0, os[q].x + 1, os[q].y));
    a += 1; b += 2; rule = "carry"; it.swap(res); return;
  }
  if (isd(it, i) && it[i].k == 1 && it[i].u == 1) {
    mpz_class V = it[i].v; vector<Os> os2 = os; os2.push_back({0, V - 1});
    L seg = Oout(os2, a); seg.pop_back();
    L P(it.begin(), it.begin() + i);
    bool walltype = !P.empty() && P.back().t == D;
    L res = ins(P);
    for (long q = (long)seg.size() - 1; q >= 0; q--) res.push_back(seg[q]);
    a = b + 3; b = 1; rule = walltype ? "wall" : (P.empty() ? "wall-top" : (P.back().t == M ? "wall-M" : "wall-Y"));
    it.swap(res); return;
  }
  if (i >= 0 && it[i].t == M && isd(it, i - 1) && it[i - 1].k == 1 && it[i - 1].u == 1) {
    mpz_class V = it[i - 1].v; L P(it.begin(), it.begin() + i - 1);
    L res = ins(P); res.push_back(dig(0, V, 0));
    for (long q = (long)os.size() - 1; q >= 0; q--) res.push_back(dig(0, os[q].x + 1, os[q].y));
    a += 1; b += 2; rule = "WM"; it.swap(res); return;
  }
  if (i >= 0 && it[i].t == M) {
    long j = i - 1; if (j < 0) die("M at top");
    L seg;
    if (!os.empty()) { L o = Oout(os, a); for (long q = (long)o.size() - 1; q >= 0; q--) seg.push_back(o[q]); }
    else seg.push_back(dig(1, 1, a));
    if (isd(it, j) && it[j].k == 0 && it[j].v >= 1) {
      L res(it.begin(), it.begin() + j); res.push_back(dig(1, it[j].u + 1, it[j].v));
      for (auto& x : seg) res.push_back(x);
      a = b + 3; b = 1; rule = "O-M0"; it.swap(res); return;
    }
    if (isd(it, j) && it[j].k == 1 && it[j].u >= 2) {
      L low; low.push_back(dig(0, it[j].u, it[j].v)); long jj = j - 1;
      while (isd(it, jj) && it[jj].k == 1 && it[jj].u >= 2 && it[jj].v >= 1) { low.insert(low.begin(), dig(0, it[jj].u, it[jj].v - 1)); jj--; }
      if (isd(it, jj) && it[jj].k == 0 && it[jj].v >= 2) {
        L res(it.begin(), it.begin() + jj); res.push_back(dig(1, it[jj].u + 1, it[jj].v - 1));
        for (auto& x : low) res.push_back(x);
        for (auto& x : seg) res.push_back(x);
        a = b + 3; b = 1; rule = "O-M1"; it.swap(res); return;
      }
      if (isd(it, jj) && it[jj].k == 1 && it[jj].u == 1) {
        mpz_class V = it[jj].v; L P(it.begin(), it.begin() + jj);
        vector<It> ds(it.begin() + jj + 1, it.begin() + j + 1);
        vector<mpz_class> vs; vs.push_back(V); for (auto& d : ds) vs.push_back(d.v);
        L res = ins(P);
        for (size_t q = 0; q <= ds.size(); q++) {
          if (q < ds.size()) res.push_back(dig(0, vs[q] - 1, ds[q].u)); else res.push_back(dig(0, vs[q], 0));
        }
        for (long q = (long)os.size() - 1; q >= 0; q--) res.push_back(dig(0, os[q].x + 1, os[q].y));
        a += 1; b += 2; rule = "WM1"; it.swap(res); return;
      }
      die("O-M1 stop");
    }
    die("M below");
  }
  if (isd(it, i) && it[i].k == 0 && it[i].v == 0 && it[i].u >= 1 && !os.empty()) {
    L seg = Oout(os, a); seg.back() = dig(1, 1, seg.back().v);
    L res(it.begin(), it.begin() + i); It y = mk(Y); y.u = it[i].u - 1; res.push_back(y);
    for (long q = (long)seg.size() - 1; q >= 0; q--) res.push_back(seg[q]);
    a = b + 3; b = 1; rule = "O-Z"; it.swap(res); return;
  }
  if (i < 0 && !os.empty()) {
    L seg = Oout(os, a); seg.back() = dig(1, 1, seg.back().v);
    L res; for (long q = (long)seg.size() - 1; q >= 0; q--) res.push_back(seg[q]);
    a = b + 3; b = 1; rule = "O-top"; it.swap(res); return;
  }
  die("blocker");
}
static void normalize(L& it, mpz_class& a) {
  bool ch = true;
  while (ch) {
    ch = false;
    if (!it.empty() && it[0].t == I) { it[0] = dig(0, 0, 1); ch = true; continue; }
    if (it.size() >= 2 && it[0].t == D && it[0].k == 1 && it[0].u == 1 && it[0].v == 0 && it[1].t == M) {
      it[0] = dig(0, 0, 1); it[1] = dig(0, 0, 1); ch = true; continue;
    }
    for (size_t i = 0; i < it.size(); i++) {
      if (it[i].t != D) continue;
      if (it[i].k == 1 && it[i].v == 0) {
        if (i + 1 < it.size() && it[i + 1].t == D) { it[i + 1].u += it[i].u; it.erase(it.begin() + i); ch = true; break; }
        if (i + 1 == it.size()) { a += it[i].u; it.pop_back(); ch = true; break; }
      }
      if (it[i].k == 1 && it[i].u == 0 && i > 0 && it[i - 1].t == D) { it[i - 1].v += it[i].v; it.erase(it.begin() + i); ch = true; break; }
    }
  }
}
// bottom run start index
static size_t runStart(const L& it) { size_t j = it.size(); while (j > 0 && it[j - 1].t == D) j--; return j; }
// one fstep: fast-forward then special. returns number of digits passed by the special sweep (from the bottom)
static long fstep(L& it, mpz_class& a, mpz_class& b) {
  size_t j0 = runStart(it); long n = (long)(it.size() - j0);
  if (n > 0) {
    // X and nextK
    mpz_class X = 0;
    for (long i = 0; i < n; i++) if (it[it.size() - 1 - i].k) mpz_setbit(X.get_mpz_t(), i);
    mpz_class best = (mpz_class(1) << n) - 1 - X, low, t;
    for (long i = 0; i < n; i++) {
      It& d = it[it.size() - 1 - i];
      mpz_class Li = d.v >= 1 ? mpz_class(d.v - 1) : mpz_class(0);
      if (d.k == 1 && d.u < 2) Li = 0;
      if (d.k == 0 && d.u == 0 && Li > 1) Li = 1;
      mpz_tdiv_r_2exp(low.get_mpz_t(), X.get_mpz_t(), i);
      t = ((Li + 1) << i) - low - 1;
      if (t < best) best = t;
    }
    mpz_class K = best;
    if (K > 0) {
      mpz_class Ki = K;
      for (long i = 0; i < n && Ki > 0; i++) {
        It& d = it[it.size() - 1 - i];
        mpz_class s = Ki + d.k;
        int nb = mpz_odd_p(s.get_mpz_t()) ? 1 : 0;
        d.u += (Ki + 1 - d.k) / 2; d.v -= Ki; d.k = nb;
        Ki = s / 2;
      }
      a += K; b += 2 * K;
    }
  }
  normalize(it, a);
  long i = (long)it.size() - 1;
  while (isd(it, i) && it[i].k == 1 && it[i].u >= 2 && it[i].v >= 1) i--;
  long passed = (long)it.size() - 1 - i;
  step(it, a, b);
  normalize(it, a);
  return passed;
}
static double nrm(const mpz_class& x, long h, const mpz_class& F) {  // x / (2^h F)
  long e1, e2; double m1 = mpz_get_d_2exp(&e1, x.get_mpz_t()); double m2 = mpz_get_d_2exp(&e2, F.get_mpz_t());
  return ldexp(m1 / m2, (int)(e1 - e2 - h));
}
static void dumpst(const L& it,const mpz_class&a,const mpz_class&b,const char*fn){FILE*g=fopen(fn,"w");fprintf(g,"%zu %s %s\n",it.size(),a.get_str().c_str(),b.get_str().c_str());for(auto&x:it){if(x.t==M)fprintf(g,"M\n");else if(x.t==I)fprintf(g,"I\n");else if(x.t==Y)fprintf(g,"Y %s\n",x.u.get_str().c_str());else fprintf(g,"D %d %s %s\n",x.k,x.u.get_str().c_str(),x.v.get_str().c_str());}fclose(g);}
int main(int argc, char** argv) {
  long NE = atol(argv[1]); long every = argc > 2 ? atol(argv[2]) : 1; long lo = argc > 3 ? atol(argv[3]) : 0;
  FILE* f = fopen("ck5000.txt", "r"); long n0; char buf[100000];
  L it; mpz_class a, b;
  fscanf(f, "%ld", &n0); fscanf(f, "%s", buf); a = mpz_class(buf); fscanf(f, "%s", buf); b = mpz_class(buf);
  for (long q = 0; q < n0; q++) {
    fscanf(f, "%s", buf);
    if (buf[0] == 'M') it.push_back(mk(M)); else if (buf[0] == 'I') it.push_back(mk(I));
    else if (buf[0] == 'Y') { It y = mk(Y); fscanf(f, "%s", buf); y.u = mpz_class(buf); it.push_back(y); }
    else { int k; fscanf(f, "%d", &k); fscanf(f, "%s", buf); mpz_class u(buf); fscanf(f, "%s", buf); mpz_class v(buf); it.push_back(dig(k, u, v)); }
  }
  fclose(f);
  vector<long> arr; vector<char> kind;
  f = fopen("ev.txt", "r"); long m; char kd[4];
  while ((long)arr.size() < NE + 300000 && fscanf(f, "%ld %s", &m, kd) == 2) { arr.push_back(m + 1); kind.push_back(kd[0]); }
  fclose(f);
  vector<mpz_class> Frem(arr.size()); mpz_class acc = 0;
  for (long q = (long)arr.size() - 1; q >= 0; q--) { if (kind[q] != 'c') acc = 0; acc += arr[q]; Frem[q] = acc; }
  long mh = (long)it.size() - 36; long ndeep = 0, ndeepo = 0;
  for (long n = 0; n < NE; n++) {
    if (n >= lo && (n % every == 0 || n % every == 1)) {
      size_t j0 = runStart(it); long rl = (long)(it.size() - j0);
      if (rl < mh) die("hidden longer than run");
      mpz_class F = Frem[n], r = F - 1, Rd, ub, A;
      double mnA = 1e300, mnB = 1e300; long hA = -1, hB = -1; long vkE = 0, ubE = 0, both = 0; double bothmin = 1e300; long bh = -1;
      long u1 = 0;
      for (long h = 0; h < mh; h++) {
        It& d = it[it.size() - mh + h];
        if (d.t != D) { u1 += 1000000; continue; }
        Rd = 2 * r + (1 - d.k); ub = d.u + r + (1 - d.k); A = d.v - Rd - 1;
        double x = nrm(A, h, F), y = nrm(ub, h, F);
        if (A < 0) x = -nrm(-A, h, F);
        if (x < mnA) { mnA = x; hA = h; }
        if (y < mnB) { mnB = y; hB = h; }
        bool pv = mpz_odd_p(mpz_class(d.v + d.k).get_mpz_t()), pu = mpz_odd_p(ub.get_mpz_t());
        if (!pv) vkE++; if (!pu) ubE++;
        if (!pv && !pu) { both++; double z = nrm(d.v, h, F); if (z < bothmin) { bothmin = z; bh = h; } }
        if (d.k == 1 && d.u < 2) u1++;
        r = 2 * r + (1 - d.k);
      }
      printf("%ld %c F=%s nd=%ld mh=%ld A=%.4g@%ld B=%.4g@%ld vkE=%ld ubE=%ld both=%ld(%.3g@%ld) d1u<2=%ld\n", n, kind[n],
             F.get_str().c_str(), ndeep, mh, mnA, hA, mnB, hB, vkE, ubE, both, bothmin, bh, u1);
      ndeep = 0;
    }
    // advance R to the end of event n
    while (true) {
      long L0 = (long)it.size(); long passed = fstep(it, a, b);
      if (passed < mh) {
        long d = (long)it.size() - L0;
        if (rule != "drop") { if (rule=="wall-Y" && ndeepo==2) { dumpst(it,a,b,"st62084.txt"); exit(0);}  ndeepo++; if (ndeepo<=12 || ndeepo%3000<3) { fprintf(stderr, "deep %s ev %ld passed %ld mh %ld a~2^%ld b~2^%ld\n", rule.c_str(), n, passed, mh, (long)mpz_sizeinbase(a.get_mpz_t(),2),(long)mpz_sizeinbase(b.get_mpz_t(),2));
  for (long q=(long)it.size()-1; q>=0 && q>=(long)it.size()-passed-4; q--) { It&x=it[q]; if (x.t==D) fprintf(stderr,"  %ld d%d(%s,%s)\n",(long)it.size()-1-q,x.k, mpz_sizeinbase(x.u.get_mpz_t(),2)>40? ("2^"+to_string(mpz_sizeinbase(x.u.get_mpz_t(),2))).c_str():x.u.get_str().c_str(), mpz_sizeinbase(x.v.get_mpz_t(),2)>40? ("2^"+to_string(mpz_sizeinbase(x.v.get_mpz_t(),2))).c_str():x.v.get_str().c_str()); else fprintf(stderr,"  %ld %c %s\n",(long)it.size()-1-q, x.t==M?'M':(x.t==Y?'Y':'I'), x.u.get_str().c_str()); if (passed>30 && (long)it.size()-1-q>12 && (long)it.size()-1-q<passed-6) q=(long)it.size()-passed+5; } } }
        ndeep++; mh += d; continue;
      }
      break;
    }
    if (kind[n] == 'o') mh++;
    if (n % 10000 == 0) { fprintf(stderr, "%ld len %zu\n", n, it.size()); fflush(stdout); }
  }
}
