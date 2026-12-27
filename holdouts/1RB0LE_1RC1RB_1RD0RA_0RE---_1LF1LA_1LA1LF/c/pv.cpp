// pv.cpp: an independent exact check of the list orbit of the Pascal table (astep of lean/End.lean), for the halt of
// 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF.
//
// What it does.  It runs the list program `astep` itself, bounce by bounce, with no closed form for many bounces
// (no Lucas theorem, no power-series algebra).  The only thing it does to be fast is evaluate the same bounces in a
// different order:
//
//   One sweep of the far list Z (far end first, n letters, parity P) gives Z' with n+1 letters,
//       Z'[0] = 0,  Z'[k+1] = Z'[k] xor q[k],  q[k] = c xor Z[0] xor ... xor Z[k-1]
//   (c = 1 xor P for a plain bounce, c = P for the far part of an even crossing bounce), and it stops at the first k
//   with Z'[k] = 1 and q[k] = 0.  This is rswL over the reversed sx of End.lean, read far end first.  So Z'[0..k] is
//   a function of c and Z[0..k-1] only.
//
//   A block of J list steps is therefore done in two parts.  The far list is cut at an even position a (a multiple
//   of 128) below which every even position holds 0.  Below a, Z'[k] = Z'[k-2] xor Z[k-2], so the even positions stay
//   0, the sweep cannot stop there (a stop needs Z'[k] = Z'[k+1] = 1), and the odd positions U[i] = Z[2i+1] follow
//   U'[i] = c xor U[0] xor ... xor U[i-1].  (1) The part above a (the window), the near part, the frozen word and
//   all the case distinctions of astep are run literally, one letter at a time, for the J steps.  Each sweep needs
//   from below a only the parity S of U at that time; the program takes the far list's parity P from a hint file,
//   uses S = P xor parity(window).  (2) Then the part below a is taken through the same sweeps, in cache-sized pieces
//   (all sweeps over one piece, then the next piece), which also yields the true parity of U before each sweep.
//   Every hinted P is checked against it.  If all agree, by induction over the sweeps every hint was right and the
//   result is exactly J steps of astep.  A wrong hint cannot give a wrong result, only a failed check.
//
// The hint file (one bit per list step: the parity of the far list swept in that step) comes from the block-jump
// program c/jump.cpp; it is not trusted.  The first sweep of every block needs no hint (the parity is counted).
//
//   g++ -O3 -march=native -o pv pv.cpp
//   ./pv selftest                  literal astep (lit.h) and the raw machine against this program, many small states
//   ./pv run   (see usage below)
#include "lit.h"
#include <immintrin.h>
using namespace std;
typedef uint64_t u64; typedef unsigned __int128 u128;
static const u64 EVEN=0x5555555555555555ULL, ODD=0xAAAAAAAAAAAAAAAAULL;
static inline u64 pfx(u64 x){ return (u64)_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)x),_mm_set1_epi64x(-1),0)); } // bit k = x[0]^..^x[k]

struct State { int kind=2; bool hasZ=false;   // 0 = T, 1 = T2, 2 = EO (hasZ: EO W (some O) p)
  vector<u64> F; size_t n=0;                  // the far list (w, or O in a crossing), far end first: bit i = letter i
  vector<uint8_t> N;                          // the near part in a crossing, nearest letter first
  vector<uint8_t> s;                          // the frozen word, a stack: back() is its nearest letter
  bool p=false, r=false; long long i=0;       // prefix, right end, list step
  u128 ms=0;                                  // machine steps since the list step 0 state
  bool crossing()const{ return kind==1 || (kind==2 && hasZ); } };
static inline int gbit(const vector<u64>&F,size_t i){ return (F[i>>6]>>(i&63))&1; }
static inline void sbit(vector<u64>&F,size_t i,int b){ if(b) F[i>>6]|=1ULL<<(i&63); else F[i>>6]&=~(1ULL<<(i&63)); }
static void fitF(State&st){ size_t nw=(st.n+63)/64; st.F.resize(nw+2,0); if(st.n&63) st.F[nw-1]&=(1ULL<<(st.n&63))-1; for(size_t w=nw;w<st.F.size();w++) st.F[w]=0; }

// The normal form used between steps.  In a crossing, zeros at the near end of O belong to N (coreO N (false :: O) =
// coreO (N ++ [false]) O), and an empty O is no crossing (coreO N [] p = coreP (N ++ [false]) false or coreP N true).
static void canonFull(State&st){
  if(!st.crossing()) return;
  while(st.n>0 && !gbit(st.F,st.n-1)){ st.n--; st.N.push_back(0); }
  if(st.n==0){ if(st.p){ st.N.push_back(0); st.p=false; } else st.p=true;
    st.n=st.N.size(); st.F.assign(st.n/64+3,0); for(size_t k=0;k<st.n;k++) sbit(st.F,k,st.N[st.n-1-k]); st.N.clear();
    if(st.kind==1) st.kind=0; else st.hasZ=false; }
  fitF(st); }

struct Hints { long long start=0, count=0; vector<u64> b; bool have=false;
  void add(const char*fn){ FILE*f=fopen(fn,"rb"); if(!f){ fprintf(stderr,"no hint file %s\n",fn); exit(2); } long long hd[2]; if(fread(hd,8,2,f)!=2) exit(2);
    vector<u64> x((hd[1]+63)/64); if(!x.empty() && fread(x.data(),8,x.size(),f)!=x.size()) exit(2); fclose(f);
    if(!have){ start=hd[0]; count=0; have=true; b.clear(); }
    if(hd[0]!=start+count){ fprintf(stderr,"hint files not consecutive: %s starts at %lld, expected %lld\n",fn,hd[0],start+count); exit(2); }
    for(long long k=0;k<hd[1];k++){ if(((count+k)&63)==0) b.push_back(0); if((x[k>>6]>>(k&63))&1) b.back()|=1ULL<<((count+k)&63); } count+=hd[1]; }
  bool has(long long i)const{ return have && i>=start && i<start+count; }
  int get(long long i)const{ long long k=i-start; return (b[k>>6]>>(k&63))&1; } };

// Second hint stream (for the Lean certificate, lean/Seg.lean `sched3`): at every list step that is a multiple of
// g_per the cut a0 (in pairs) is put g_D pairs from the near end of the far list (plus the near part in a crossing),
// rounded down to g_rnd; the bit of a sweeping step is the parity of the odd letters below a0 before that sweep.
static size_t g_a0=0, g_D=262144, g_per=65536, g_rnd=65536; static bool g_h2=false; static long long g_h2start=0; static vector<u64> g_h2bits;
static vector<uint8_t> g_Sfar; static size_t g_farWords=0;
#define SNAPFAR(b0) if(g_h2 && (b0)==g_farWords){ g_Sfar.resize(J); for(size_t jj=0;jj<J;jj++) g_Sfar[jj]=(cm[jj]!=0) != (cp[jj]!=0); }
struct Params { size_t marginT=256, marginX=8192, maxSteps=2048, maxWin=1u<<20; bool noBulk=false; };
struct Stats { long long blocks=0, levels=0, hintChecks=0, firstChecks=0, bigWindow=0, underflow=0; u128 wordLevels=0; double tWin=0,tBulk=0,tConv=0; };
static string failWhy;

// The part of the far list below a, odd positions only, taken through the sweeps with constants cp[j]:
// U'[i] = c xor U[0] xor ... xor U[i-1].  Strue[j] is the parity of that part before sweep j.
// Scalar form (the reference): per word, pre = running XOR inside the word, out = (pre << 1) xor m, where m is all
// ones iff c xor (parity of the words before) is 1.
static void bulkPassScalar(vector<u64>&U,const vector<uint8_t>&cp,vector<uint8_t>&Strue){
  size_t J=cp.size(), nw=U.size(); vector<u64> cm(J); for(size_t j=0;j<J;j++) cm[j]=cp[j]?~0ULL:0;
  const size_t CH=1024;
  for(size_t b0=0;b0<nw;b0+=CH){ SNAPFAR(b0) size_t e=min(nw,b0+CH); u64*u=U.data();
    for(size_t j=0;j<J;j++){ u64 m=cm[j];
      for(size_t w=b0;w<e;w++){ u64 pre=pfx(u[w]); u[w]=(pre<<1)^m; m^=(u64)((long long)pre>>63); }
      cm[j]=m; } }
  Strue.resize(J); for(size_t j=0;j<J;j++) Strue[j]=((cm[j]&1)!=0) != (cp[j]!=0); }
// The same, eight words at a time (AVX-512, VPCLMULQDQ).  PX[k] bit i = parity of bits 0..i-1 of k.
static uint8_t PX[256]; static bool pxInit=false;
#if defined(__AVX512F__) && defined(__VPCLMULQDQ__) && defined(__AVX512DQ__)
static void bulkPass(vector<u64>&U,const vector<uint8_t>&cp,vector<uint8_t>&Strue){
  if(!pxInit){ for(int k=0;k<256;k++){ int v=0,q=0; for(int i=0;i<8;i++){ v|=q<<i; q^=(k>>i)&1; } PX[k]=v; } pxInit=true; }
  size_t J=cp.size(), nw=U.size(); vector<uint8_t> cm(J); for(size_t j=0;j<J;j++) cm[j]=cp[j]?0xFF:0;   // 0xFF iff c xor parity so far
  const size_t CH=1024; const __m512i ones=_mm512_set1_epi64(-1);
  for(size_t b0=0;b0<nw;b0+=CH){ SNAPFAR(b0) size_t e=min(nw,b0+CH), e8=b0+((e-b0)&~(size_t)7); u64*u=U.data();
    for(size_t j=0;j<J;j++){ uint8_t m=cm[j]; size_t w=b0;
      for(;w<e8;w+=8){ __m512i x=_mm512_loadu_si512((const void*)(u+w));
        __m512i lo=_mm512_clmulepi64_epi128(x,ones,0x00), hi=_mm512_clmulepi64_epi128(x,ones,0x01);
        __m512i pre=_mm512_unpacklo_epi64(lo,hi); unsigned k=_mm512_movepi64_mask(pre);
        uint8_t mm=PX[k]^m; __m512i out=_mm512_xor_si512(_mm512_slli_epi64(pre,1),_mm512_movm_epi64((__mmask8)mm));
        _mm512_storeu_si512((void*)(u+w),out); m^=(uint8_t)(-(__builtin_popcount(k)&1)); }
      u64 ms=m?~0ULL:0; for(;w<e;w++){ u64 pre=pfx(u[w]); u[w]=(pre<<1)^ms; ms^=(u64)((long long)pre>>63); }
      cm[j]=ms?0xFF:0; } }
  Strue.resize(J); for(size_t j=0;j<J;j++) Strue[j]=(cm[j]!=0) != (cp[j]!=0); }
#else
static void bulkPass(vector<u64>&U,const vector<uint8_t>&cp,vector<uint8_t>&Strue){ bulkPassScalar(U,cp,Strue); }
#endif
// the definition, bit by bit (self test only)
static void bulkPassNaive(vector<u64>&U,const vector<uint8_t>&cp,vector<uint8_t>&Strue){ size_t n=U.size()*64; Strue.clear();
  for(uint8_t c:cp){ int acc=c; for(size_t i=0;i<n;i++){ int b=(U[i>>6]>>(i&63))&1; if(acc) U[i>>6]|=1ULL<<(i&63); else U[i>>6]&=~(1ULL<<(i&63)); acc^=b; } Strue.push_back(acc^c); } }

// One block of at most maxSteps list steps.  Returns 1 if the steps were done, 0 if astep fails (failWhy says how;
// st is then the state at which it fails), and exits with an error if a hint does not check.
static int block(State&st,long long maxSteps,const Hints&H,const Params&P,Stats&S){
  auto t0=chrono::steady_clock::now();
  canonFull(st);
  if(g_h2){ if(st.i%(long long)g_per==0){ size_t L=st.n+(st.crossing()?st.N.size():0); g_a0=((L/2>g_D?L/2-g_D:0)/g_rnd)*g_rnd; }
    maxSteps=min<long long>(maxSteps,(long long)g_per-st.i%(long long)g_per); }
  // cut
  size_t margin = st.crossing()? P.marginX : P.marginT; size_t a = st.n>margin ? ((st.n-margin)&~(size_t)127) : 0; if(P.noBulk) a=0;
  vector<u64> U(a/128); int S0=0;
  for(size_t w=0;w<a/64;w++){ u64 x=st.F[w]; if(x&EVEN){ a=(w*64)&~(size_t)127; U.resize(a/128); break; }
    u64 u=_pext_u64(x,ODD); if(w&1) U[w>>1]|=u<<32; else U[w>>1]=u; }
  for(u64 x:U) S0^=__builtin_parityll(x);
  vector<uint8_t> Wf(st.n-a); for(size_t k=a;k<st.n;k++) Wf[k-a]=gbit(st.F,k);
  if(Wf.size()>P.maxWin){ S.bigWindow++; maxSteps=min<long long>(maxSteps,16); }
  auto t1=chrono::steady_clock::now();
  // the window, literally
  vector<uint8_t> cps, Simp; vector<long long> lvStep; vector<uint8_t> newW, sxN, acc, popped; bool failed=false; long long done=0;
  int kind=st.kind; bool hasZ=st.hasZ, p=st.p, r=st.r; vector<uint8_t>&N=st.N; vector<uint8_t>&s=st.s; u128 ms=st.ms;
  auto parW=[&](){ int q=0; for(uint8_t x:Wf) q^=x; return q; };
  auto getP=[&](long long step,int pw)->int{   // parity of the far list at this sweep
    if(a==0) return pw;                        // no part below the cut: counted
    if(cps.empty()){ int Pt=S0^pw; if(H.has(step)){ S.firstChecks++; if(H.get(step)!=Pt){ fprintf(stderr,"HINT MISMATCH (first sweep of a block) at list step %lld\n",step); exit(4); } } return Pt; }
    if(!H.has(step)){ fprintf(stderr,"no hint for list step %lld\n",step); exit(4); }
    return H.get(step); };
  // sweep of the far window from carry S (parity below the cut) with constant c: fills newW; returns stop index or -1; e is the final state
  auto farSweep=[&](int c,int Sin,int&e)->long{ newW.clear(); newW.push_back(0); int pz=Sin; e=0; size_t m=Wf.size();
    for(size_t k=0;k<m;k++){ int q=c^pz; if(e&&!q) return (long)k; e^=q; newW.push_back(e); pz^=Wf[k]; } return -1; };
  // the right end (endS) once the frozen word is used up: W is Wf (no crossing) or N (crossing), nearest letter = back of Wf / front of N
  while(done<maxSteps){
    bool cr = kind==1 || (kind==2&&hasZ);
    if(cr && Wf.empty()){ if(a>0) S.underflow++; break; }            // refill from below the cut (or O is used up)
    if(P.noBulk==false && a>0 && cps.size()>=1 && !H.has(st.i+done)) { /* next sweep may need a hint we do not have */ if(!H.have) break; }
    long long step=st.i+done;
    if(!cr){
      int pw=parW(); int Pp=getP(step,pw); int Sin=Pp^pw; int c=1^Pp; cps.push_back(c); Simp.push_back(Sin); lvStep.push_back(step);
      size_t nfar=a+Wf.size(); int q0=1^Pp; bool p2=p^(bool)q0; ms+=1+2*(u128)nfar+((p!=(bool)q0)?5:3);
      int e; long k=farSweep(c,Sin,e);
      if(k>=0){ // stop inside the zone: the rest of the sweep's input becomes the frozen word
        size_t m=Wf.size(); acc.assign(m,0); int pz=Sin; for(size_t j=0;j<m;j++){ acc[j]=c^pz; pz^=Wf[j]; }
        if(kind==0) s.push_back(1); else { s.clear(); r=false; }
        for(size_t j=m;j-->(size_t)k+1;) s.push_back(acc[j]);
        ms+=2*(u128)(a+k); Wf.swap(newW); kind=0; hasZ=false; p=p2; }
      else { u128 consumed=nfar; bool stopped=false;
        if(kind==0){ e^=1; newW.push_back(e); consumed++;
          while(!s.empty()){ int x=s.back(); s.pop_back(); if(e&&!x){ stopped=true; break; } e^=x; newW.push_back(e); consumed++; } }
        ms+=2*consumed; bool rr=(kind==0)?r:false; Wf.swap(newW); p=p2;
        if(stopped){ kind=0; }
        else if(!e&&!rr){ kind=1; hasZ=false; N.clear(); r=true; ms+=5; }
        else if(e&&rr){ kind=2; hasZ=false; r=false; }
        else { Wf.push_back(0); kind=0; hasZ=false; r=true; ms+=6; } }
    } else {
      int qN=1; for(uint8_t x:N) qN^=x; u128 dms=1+2*(u128)N.size();
      // the near part: rswL false [] ((sx true N).reverse ++ t), worked out first so that a failing step changes nothing
      sxN.resize(N.size()); { int q=1; for(size_t j=0;j<N.size();j++){ q^=N[j]; sxN[j]=q; } }
      acc.clear(); int e=0; long stopj=-1; for(size_t j=N.size();j-->0;){ int x=sxN[j]; if(e&&!x){ stopj=(long)j; break; } e^=x; acc.push_back(e); }
      bool stopped=false; bool rr=(kind==1)?r:false; popped.clear();
      if(stopj<0 && kind==1){ e^=1; acc.push_back(e);
        while(!s.empty()){ int x=s.back(); s.pop_back(); popped.push_back(x); if(e&&!x){ stopped=true; break; } e^=x; acc.push_back(e); } }
      auto unpop=[&](){ for(size_t j=popped.size();j-->0;) s.push_back(popped[j]); };
      if(stopj<0 && !stopped && !e && !rr){ unpop(); failWhy="F reaches the blank end inside a crossing (endS false false (some _))"; failed=true; break; }
      // the far part
      bool p2=p;
      if(qN){ if(!Wf.back()){ fprintf(stderr,"internal: O not in normal form\n"); exit(5); } Wf.back()=0; dms+=3; }
      else { int pw=parW(); int Pp=getP(step,pw); int Sin=Pp^pw; int c=Pp; int e2; long k=farSweep(c,Sin,e2); size_t nfar=a+Wf.size();
        if(k>=0 || e2){ unpop(); char b[300]; snprintf(b,300,"even crossing bounce blocked by its far part: the right sweep over the far part (%zu letters) %s",nfar,
            k>=0?"stops inside it":"reaches its near end in state E (rswL returns e = true)"); failWhy=b; failed=true; break; }
        cps.push_back(c); Simp.push_back(Sin); lvStep.push_back(step);
        dms+=1+2*(u128)nfar+((p!=(bool)Pp)?5:3)+2*(u128)nfar+1; Wf.swap(newW); p2=p^(bool)Pp; }
      if(stopj>=0){ if(kind==1) s.push_back(1); else s.clear(); for(long j=0;j<stopj;j++) s.push_back(sxN[j]); stopped=true; }
      dms+=2*(u128)acc.size();
      N.assign(acc.rbegin(),acc.rend()); p=p2;
      if(stopped){ kind=1; hasZ=false; r=rr; }
      else if(e&&rr){ kind=2; hasZ=true; r=false; }
      else { N.insert(N.begin(),0); kind=1; hasZ=false; r=true; dms+=6; }
      ms+=dms;
    }
    done++;
    if(kind==1 || (kind==2&&hasZ)){ while(!Wf.empty() && !Wf.back()){ Wf.pop_back(); N.push_back(0); } }
  }
  if(failed && done==0) return 0;      // astep fails at st (nothing was changed; a first sweep's parity is counted, not hinted)
  if(done==0){ fprintf(stderr,"internal: empty block at list step %lld\n",st.i); exit(5); }
  auto t2=chrono::steady_clock::now();
  // the part below the cut, through the same sweeps; check every parity that was used
  if(g_h2 && !cps.empty()){ if(2*g_a0>a || (g_a0&65535)){ fprintf(stderr,"second hints: the cut a0 = %zu pairs does not fit below the window cut %zu at list step %lld\n",g_a0,a,st.i); exit(6); } g_farWords=g_a0/64; g_Sfar.assign(cps.size(),0); }
  if(a>0 && !cps.empty()){ vector<uint8_t> St; bulkPass(U,cps,St);
    if(g_h2) for(size_t j=0;j<cps.size();j++) if(g_Sfar[j]){ long long k=lvStep[j]-g_h2start; if((size_t)(k>>6)>=g_h2bits.size()) g_h2bits.resize((k>>6)+1,0); g_h2bits[k>>6]|=1ULL<<(k&63); } S.wordLevels+=(u128)U.size()*cps.size();
    for(size_t j=0;j<cps.size();j++){ S.hintChecks++; if(St[j]!=Simp[j]){ fprintf(stderr,"HINT MISMATCH at list step %lld (sweep %zu of its block): parity below the cut is %d, the hint implies %d\n",lvStep[j],j,(int)St[j],(int)Simp[j]); exit(4); } } }
  auto t3=chrono::steady_clock::now();
  S.levels+=cps.size(); S.blocks++;
  st.n=a+Wf.size(); st.F.resize((st.n+63)/64+2,0);
  for(size_t w=0;w<a/64;w++){ u64 u=(U[w>>1]>>(32*(w&1)))&0xFFFFFFFFULL; st.F[w]=_pdep_u64(u,ODD); }
  for(size_t w=a/64;w<st.F.size();w++) st.F[w]=0;
  for(size_t k=0;k<Wf.size();k++) if(Wf[k]) st.F[(a+k)>>6]|=1ULL<<((a+k)&63);
  st.i+=done; st.kind=kind; st.hasZ=hasZ; st.p=p; st.r=r; st.ms=ms; canonFull(st);
  auto t4=chrono::steady_clock::now(); auto d=[](auto x,auto y){ return chrono::duration<double>(y-x).count(); };
  S.tConv+=d(t0,t1)+d(t3,t4); S.tWin+=d(t1,t2); S.tBulk+=d(t2,t3);
  return 1; }

// ---- conversions, files ----
static lit::AS toLit(const State&st){ lit::AS a; a.kind=st.kind; a.hasZ=st.hasZ; a.p=st.p; a.r=st.r;
  lit::L far(st.n); for(size_t k=0;k<st.n;k++) far[st.n-1-k]=gbit(st.F,k);
  if(st.crossing()){ a.w=st.N; a.O=far; } else a.w=far;
  a.s.assign(st.s.rbegin(),st.s.rend()); if(st.kind==2){ a.s.clear(); a.r=false; } return a; }
static State fromLit(const lit::AS&a){ State st; st.kind=a.kind; st.hasZ=a.hasZ; st.p=a.p; st.r=a.r; bool cr=a.kind==1||(a.kind==2&&a.hasZ);
  const lit::L&far=cr?a.O:a.w; st.n=far.size(); st.F.assign(st.n/64+3,0); for(size_t k=0;k<st.n;k++) sbit(st.F,k,far[st.n-1-k]);
  if(cr) st.N=a.w; st.s.assign(a.s.rbegin(),a.s.rend()); canonFull(st); return st; }
static void canonLit(lit::AS&a){ bool cr=a.kind==1||(a.kind==2&&a.hasZ); if(!cr) return; size_t z=0; while(z<a.O.size()&&!a.O[z]){ a.w.push_back(0); z++; } a.O.erase(a.O.begin(),a.O.begin()+z);
  if(a.O.empty()){ if(a.p){ a.w.push_back(0); a.p=false; } else a.p=true; if(a.kind==1) a.kind=0; else a.hasZ=false; } }
static bool sameLit(const lit::AS&a,const lit::AS&b){ return a.kind==b.kind&&a.hasZ==b.hasZ&&a.w==b.w&&a.O==b.O&&a.s==b.s&&a.p==b.p&&(a.kind==2||a.r==b.r); }
static bool sameState(const State&x,const State&y){ if(x.kind!=y.kind||x.hasZ!=y.hasZ||x.n!=y.n||x.p!=y.p||(x.kind!=2&&x.r!=y.r)||x.N!=y.N) return false;
  if(x.kind!=2 && x.s!=y.s) return false; for(size_t w=0;w<(x.n+63)/64;w++) if(x.F[w]!=y.F[w]) return false; return true; }
// a state saved by startlist.cpp / jump.cpp (layout as in lit::loadState), kept bit-packed
static bool loadJump(const char*fn,State&st){ FILE*f=fopen(fn,"rb"); if(!f) return false; long long c[9]; int h[4]; if(fread(c,8,9,f)!=9||fread(h,4,4,f)!=4){ fclose(f); return false; }
  auto rd=[&](vector<u64>&w,size_t&n){ u64 nn; if(fread(&nn,8,1,f)!=1) return false; n=nn; w.assign((n+63)/64+2,0); size_t k=(n+63)/64; return k==0 || fread(w.data(),8,k,f)==k; };
  vector<u64> W,O,Sv; size_t nW,nO,nS; bool ok=rd(W,nW)&&rd(O,nO)&&rd(Sv,nS); fclose(f); if(!ok) return false;
  st=State(); st.i=c[0]; st.kind=h[0]; st.p=h[1]; st.r=h[2]; st.hasZ=(st.kind==2&&h[3]);
  if(st.crossing()){ st.F=O; st.n=nO; st.N.resize(nW); for(size_t k=0;k<nW;k++) st.N[nW-1-k]=gbit(W,k); } else { st.F=W; st.n=nW; }
  if(st.kind!=2){ st.s.resize(nS); for(size_t k=0;k<nS;k++) st.s[k]=gbit(Sv,k); } else st.r=false;
  fitF(st); canonFull(st); return true; }
// this program's own checkpoint
static void savePV(const string&fn,const State&st,const Stats&S){ string t=fn+".tmp"; FILE*f=fopen(t.c_str(),"wb"); u64 hd[12]={0x5056434b50543031ULL,(u64)st.kind,(u64)st.hasZ,(u64)st.p,(u64)st.r,(u64)st.i,(u64)st.ms,(u64)(st.ms>>64),(u64)st.n,(u64)st.N.size(),(u64)st.s.size(),0};
  fwrite(hd,8,12,f); fwrite(&S,sizeof S,1,f); fwrite(st.F.data(),8,(st.n+63)/64,f); if(!st.N.empty()) fwrite(st.N.data(),1,st.N.size(),f);
  vector<u64> sb((st.s.size()+63)/64,0); for(size_t k=0;k<st.s.size();k++) if(st.s[k]) sb[k>>6]|=1ULL<<(k&63); if(!sb.empty()) fwrite(sb.data(),8,sb.size(),f);
  u64 x=0x9E3779B97F4A7C15ULL; for(size_t w=0;w<(st.n+63)/64;w++){ x=(x^st.F[w])*0x100000001b3ULL; x^=x>>31; } for(u64 v:sb){ x=(x^v)*0x100000001b3ULL; x^=x>>31; } fwrite(&x,8,1,f);
  fflush(f); fsync(fileno(f)); fclose(f); rename(t.c_str(),fn.c_str()); }
static bool loadPV(const string&fn,State&st,Stats&S){ FILE*f=fopen(fn.c_str(),"rb"); if(!f) return false; u64 hd[12]; if(fread(hd,8,12,f)!=12||hd[0]!=0x5056434b50543031ULL){ fclose(f); return false; }
  if(fread(&S,sizeof S,1,f)!=1){ fclose(f); return false; }
  st=State(); st.kind=hd[1]; st.hasZ=hd[2]; st.p=hd[3]; st.r=hd[4]; st.i=hd[5]; st.ms=((u128)hd[7]<<64)|hd[6]; st.n=hd[8]; st.N.resize(hd[9]); st.s.resize(hd[10]);
  size_t nw=(st.n+63)/64; st.F.assign(nw+2,0); bool ok=(nw==0||fread(st.F.data(),8,nw,f)==nw) && (st.N.empty()||fread(st.N.data(),1,st.N.size(),f)==st.N.size());
  vector<u64> sb((st.s.size()+63)/64,0); ok=ok&&(sb.empty()||fread(sb.data(),8,sb.size(),f)==sb.size()); u64 x0; ok=ok&&fread(&x0,8,1,f)==1; fclose(f); if(!ok) return false;
  u64 x=0x9E3779B97F4A7C15ULL; for(size_t w=0;w<nw;w++){ x=(x^st.F[w])*0x100000001b3ULL; x^=x>>31; } for(u64 v:sb){ x=(x^v)*0x100000001b3ULL; x^=x>>31; } if(x!=x0) return false;
  for(size_t k=0;k<st.s.size();k++) st.s[k]=(sb[k>>6]>>(k&63))&1; return true; }
static string u128s(u128 v){ if(v==0) return "0"; string o; while(v){ o+=char('0'+(int)(v%10)); v/=10; } reverse(o.begin(),o.end()); return o; }
static State startE(){ lit::AS a; a.kind=2; a.hasZ=false; a.w={1,0,1,0,0,0}; a.p=true; a.r=false; return fromLit(a); }   // EO [b,a,b,a,a,a] none true (lean/Start.lean)
static u64 digest(const State&st){ u64 x=0xcbf29ce484222325ULL; auto mix=[&](u64 v){ x=(x^v)*0x100000001b3ULL; x^=x>>29; };
  mix(st.kind); mix(st.hasZ); mix(st.p); mix(st.kind==2?0:st.r); mix(st.n); for(size_t w=0;w<(st.n+63)/64;w++) mix(st.F[w]); mix(st.N.size()); for(uint8_t v:st.N) mix(v);
  if(st.kind!=2){ mix(st.s.size()); u64 acc=0; for(size_t k=0;k<st.s.size();k++){ acc|=(u64)st.s[k]<<(k&63); if((k&63)==63){ mix(acc); acc=0; } } mix(acc); } return x; }

// ---- raw machine, for the self test ----
static const char*TNF="1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF";
// run the machine from cfg(a) for exactly ms transitions; true if it then is exactly at cfg(b)
static bool rawCheck(const lit::AS&a,const lit::AS&b,u64 ms){ lit::L La,Ra,Lb,Rb; lit::cfg(a,La,Ra); lit::cfg(b,Lb,Rb);
  size_t M=ms+8+Lb.size()+Rb.size(); size_t SZ=2*M+La.size()+Ra.size(); vector<uint8_t> t(SZ,0); size_t h=M+La.size();
  for(size_t i=0;i<La.size();i++) t[h-1-i]=La[i]; for(size_t i=0;i<Ra.size();i++) t[h+i]=Ra[i]; int s=0;
  for(u64 i=0;i<ms;i++){ int c=t[h]; const char*q=TNF+s*7+c*3; if(q[0]=='-') return false; t[h]=q[0]-'0'; if(q[1]=='R') h++; else h--; s=q[2]-'A'; }
  if(s!=0) return false;
  for(size_t j=0;j<h;j++){ int want = j<Lb.size()?Lb[j]:0; if(t[h-1-j]!=want) return false; }
  for(size_t j=0;h+j<SZ;j++){ int want = j<Rb.size()?Rb[j]:0; if(t[h+j]!=want) return false; }
  return true; }

int main(int argc,char**argv){
  if(argc<2){ puts("usage: pv selftest | pv run START UNTIL [hint files...]   (env: EXPECT=jump state to compare with at UNTIL, CK=checkpoint file, HINT2=file for the second hints, PV_STEPS, PV_MT, PV_MX, NOBULK=1, FAILOUT=file)"); return 1; }
  string mode=argv[1];
  if(mode=="bench"){ size_t nw=atol(argv[2]), J=atol(argv[3]); vector<u64> U(nw); mt19937_64 g(1); for(auto&x:U) x=g(); vector<uint8_t> cp(J),S; for(auto&c:cp) c=g()&1;
    for(int v=0;v<2;v++){ vector<u64> V=U; auto t0=chrono::steady_clock::now(); if(v) bulkPass(V,cp,S); else bulkPassScalar(V,cp,S); double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
      printf("%s: %.3f ns per word and sweep\n",v?"vector":"scalar",el*1e9/(double)nw/(double)J); } return 0; }
  if(mode=="selftest"){
    { mt19937_64 g(7); for(int it=0;it<300;it++){ size_t nw=g()%40, J=1+g()%9; if(it>=250){ nw=1000+g()%3000; J=1+g()%4; } vector<u64> U(nw); for(auto&x:U) x=(g()%4==0)?0:g(); vector<uint8_t> cp(J); for(auto&c:cp) c=g()&1;
        vector<u64> A=U,B=U,C=U; vector<uint8_t> SA,SB,SC; bulkPassNaive(A,cp,SA); bulkPassScalar(B,cp,SB); bulkPass(C,cp,SC);
        if(A!=B||A!=C||SA!=SB||SA!=SC){ printf("bulk pass differs from its definition, it %d\n",it); return 1; } }
      puts("selftest 0 ok: the sweeps below the cut (scalar and vector code) agree with the bit-by-bit definition on 300 random inputs"); }
    // (1) random small states: literal astep vs one block step of this program, and the machine-step count vs the raw machine
    mt19937_64 rng(12345); long long nst=0,nfail=0,nraw=0; Hints H; Params P; P.noBulk=true; Stats S;
    for(int it=0;it<400000;it++){ lit::AS a; int kk=rng()%5; a.kind = kk<2?0:kk<4?1:2; a.hasZ=(a.kind==2 && rng()%2);
      auto rl=[&](size_t mx,int dens){ lit::L v(rng()%(mx+1)); for(auto&x:v) x=(int)(rng()%100)<dens; return v; }; int dens=10+rng()%70;
      a.w=rl(14,dens); if(a.kind==1||a.hasZ) a.O=rl(14,dens); if(a.kind!=2){ a.s=rl(8,50); a.r=rng()%2; } a.p=rng()%2;
      lit::AS b; string why; bool ok=lit::astep(a,b,why); State st=fromLit(a); lit::AS a2=toLit(st); // canonical form of a
      lit::AS ac=a; canonLit(ac); if(!sameLit(ac,a2)){ printf("canon differs, it %d\n",it); return 1; }
      State st2=st; int res=block(st2,1,H,P,S);
      if(!ok){ nfail++; if(res!=0){ printf("literal fails (%s), pv does not, it %d\n",why.c_str(),it); return 1; } continue; }
      if(res!=1){ printf("pv fails (%s), literal does not, it %d\n",failWhy.c_str(),it); return 1; }
      lit::AS bc=b; canonLit(bc); if(!sameLit(bc,toLit(st2))){ printf("step differs, it %d\n",it); return 1; }
      nst++; if(it%4==0){ nraw++; if(!rawCheck(a,b,(u64)(st2.ms-st.ms))){ printf("machine-step count wrong, it %d (claimed %s)\n",it,u128s(st2.ms-st.ms).c_str()); return 1; } } }
    printf("selftest 1 ok: %lld random states stepped as the literal astep does, %lld on which both fail, %lld machine-step counts confirmed by the raw machine\n",nst,nfail,nraw);
    // (2) the real orbit from the start, literal vs this program step by step, and the cumulative machine steps vs the raw machine from blank
    { State st=startE(); lit::AS a=toLit(st); long long K=argc>2?atoll(argv[2]):20000; lit::AS a0=a;
      for(long long i=0;i<K;i++){ lit::AS b; string why; if(!lit::astep(a,b,why)){ printf("literal fails at %lld\n",i); return 1; } if(block(st,1,H,P,S)!=1){ printf("pv fails at %lld\n",i); return 1; }
        lit::AS bc=b; canonLit(bc); if(!sameLit(bc,toLit(st))){ printf("orbit differs at step %lld\n",i+1); return 1; } a=b; }
      printf("selftest 2 ok: %lld list steps from EO [b,a,b,a,a,a] p=1 agree with the literal astep; machine steps since list step 0: %s\n",K,u128s(st.ms).c_str());
      // raw machine from blank: 48 steps to the start state, then st.ms more to the state after K list steps
      long long K2=min<long long>(K,3000); State s2=startE(); for(long long i=0;i<K2;i++) block(s2,1,H,P,S);
      lit::L Lb,Rb; lit::AS b=toLit(s2); lit::cfg(b,Lb,Rb); u64 tot=48+(u64)s2.ms; size_t SZ=(size_t)1<<26; vector<uint8_t> t(SZ,0); size_t h=SZ/2; int q=0; bool halted=false;
      for(u64 i=0;i<tot;i++){ int c=t[h]; const char*x=TNF+q*7+c*3; if(x[0]=='-'){ halted=true; break; } t[h]=x[0]-'0'; if(x[1]=='R') h++; else h--; q=x[2]-'A'; if(h<8||h>SZ-8){ halted=true; break; } }
      bool ok=!halted && q==0; for(size_t j=0;ok&&j<h;j++){ int want=j<Lb.size()?Lb[j]:0; if(t[h-1-j]!=want) ok=false; } for(size_t j=0;ok&&h+j<SZ;j++){ int want=j<Rb.size()?Rb[j]:0; if(t[h+j]!=want) ok=false; }
      if(!ok){ printf("raw machine from blank does not reach the list state %lld after %llu steps\n",K2,(unsigned long long)tot); return 1; }
      printf("selftest 3 ok: the machine from blank tape is at cfg(list state %lld) after exactly 48 + %s steps\n",K2,u128s(s2.ms).c_str()); }
    return 0; }
  if(mode=="run"){
    Params P; if(getenv("PV_STEPS")) P.maxSteps=atol(getenv("PV_STEPS")); if(getenv("PV_MT")) P.marginT=atol(getenv("PV_MT")); if(getenv("PV_MX")) P.marginX=atol(getenv("PV_MX")); if(getenv("NOBULK")) P.noBulk=true;
    State st; Stats S; string start=argv[2]; long long until=atoll(argv[3]); Hints H; for(int k=4;k<argc;k++) H.add(argv[k]);
    const char*CK=getenv("CK"); bool resumed=false; if(getenv("PV_D")) g_D=atol(getenv("PV_D")); if(getenv("PV_PER")) g_per=atol(getenv("PV_PER"));
    if(CK && loadPV(CK,st,S)){ resumed=true; printf("resumed from %s at list step %lld\n",CK,st.i); }
    else if(start=="E") st=startE(); else if(!loadJump(start.c_str(),st)){ printf("cannot load %s\n",start.c_str()); return 2; }
    if(!resumed) printf("start: list step %lld, digest %016llx\n",st.i,(unsigned long long)digest(st));
    if(getenv("HINT2")){ if(st.i%(long long)g_per){ puts("HINT2 needs a start that is a multiple of 65536 list steps"); return 2; } g_h2=true; g_h2start=st.i; }
    auto t0=chrono::steady_clock::now(), tl=t0, tp=t0; long long i0=st.i; bool failed=false;
    auto line=[&](const char*tag){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
      printf("%s list step %lld kind %s far %zu near %zu frozen %zu p %d | blocks %lld sweeps %lld parity checks %lld + %lld big-window %lld | machine steps since start %s | win %.0fs bulk %.0fs conv %.0fs | %.0f s\n",tag,st.i,
        st.kind==0?"T":st.kind==1?"T2":st.hasZ?"EO+":"EO",st.n,st.N.size(),st.s.size(),(int)st.p,S.blocks,S.levels,S.hintChecks,S.firstChecks,S.bigWindow,u128s(st.ms).c_str(),S.tWin,S.tBulk,S.tConv,el); fflush(stdout); };
    while(st.i<until){ long long mx=min<long long>(P.maxSteps,until-st.i); if(!H.have && !P.noBulk) mx=1;
      int res=block(st,mx,H,P,S);
      if(res==0){ failed=true; break; }   // astep returns none at st
      auto now=chrono::steady_clock::now();
      if(chrono::duration<double>(now-tp).count()>60){ line("  at"); tp=now; }
      if(CK && chrono::duration<double>(now-tl).count()>240){ savePV(CK,st,S); tl=now; } }
    if(CK && !failed) savePV(CK,st,S);
    if(g_h2){ long long cnt=st.i-g_h2start; g_h2bits.resize((cnt+63)/64,0); FILE*f=fopen(getenv("HINT2"),"wb"); long long hd[2]={g_h2start,cnt}; fwrite(hd,8,2,f); fwrite(g_h2bits.data(),8,g_h2bits.size(),f); fclose(f); }
    line(failed?"FAILS at":"reached");
    printf("digest %016llx\n",(unsigned long long)digest(st));
    if(failed){ printf("astep returns none at list step %lld: %s\n",st.i,failWhy.c_str()); }
    if(getenv("EXPECT")){ State ex; if(!loadJump(getenv("EXPECT"),ex)){ puts("cannot load EXPECT"); return 2; }
      bool same=sameState(st,ex)&&st.i==ex.i; printf("compare with %s (list step %lld): %s\n",getenv("EXPECT"),ex.i,same?"IDENTICAL state":"DIFFERENT"); if(!same) return 8; }
    return failed?10:0; }
  return 1; }
