// startlist.cpp: the bit-parallel list machine of holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/c/bitlist.cpp
// (copied unchanged below except main), started from the first right turn of the Pascal table started in another
// state.  START selects the start (list state EO W none p, W nearest first, as in the members' lean/Start.lean,
// lean/Mirror.lean):
//   START=A  EO [b,a] p=1          1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF (blank, state A)
//   START=C  EO [b,a,b,a] p=1      1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA--- (mirror; Pascal table from state C)
//   START=D  EO [b,a,b,a,a,a] p=0  1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB (mirror; Pascal table from state D)
//   START=E  EO [b,a,b,a,a,a] p=1  1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF (Pascal table from state E)
//   START=baba:0 (letters a/b nearest first, then p), or START=@file holding that string: any EO start.  baba:0 is
//            the slow twin table 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF from state C, i.e. the mirror image of
//            1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD (observed with tmfind, not proved); see RESULTS
// Modes:
//   START=X ./startlist verify K            bit version vs byte version, state for state
//   START=X ./startlist tmcheck K H         run the Pascal table from blank tape in state X for H steps and check that
//                                           the configurations cfgOf(list state i), i < K, occur in that run in order
//   TMM=<table> TMQ=<state> ./startlist tmfind K H   find the first right turn (EO) of that table's run from blank tape
//                                           in state TMQ, then check the list orbit from there as tmcheck does;
//                                           with REFIND=1, after a failure of the list program look for the next EO
//   START=X ./startlist lr K               longrun job (checkpoint contract of notes/long-runs.md, files in $LR_CKPT)
//   START=X ./startlist hashes K           a hash of each list state (orbit-merging test)
//   START=X NT=1 ./startlist run K ck.bin [resume.bin]   as bitlist run
// g++ -O3 -march=native -fopenmp -o startlist startlist.cpp
// A bit-parallel list machine for 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF (lean/End.lean `astep`), 64 letters per
// machine word, for the halt hunt on the real orbit.  Same steps and output as listmachine.cpp; `verify` checks it
// against the byte version state for state.
//
// Lists are stored farthest-first (index 0 = the far end), so the near end is the back.  Then one bounce needs no
// reversal: reading `sx q w` backwards is the exclusive running XOR of the stored word, and the swept zone comes out in
// stored order.  The frozen word s is a stack whose top is its nearest letter.  A bounce is one fused pass (both running
// XORs and the rswL stop test), split over NT threads by a parity pre-pass once the zone has more than TH words.
//
//   g++ -O3 -march=native -fopenmp -o bitlist bitlist.cpp
//   ./bitlist verify 150000                          compare with the byte version for 150,000 steps
//   NT=3 ./bitlist run 100000000 ck.bin [resume.bin] run; checkpoint to ck.bin every 10 minutes; on a failure of
//                                                    astep the state before it goes to ck.bin.fail
//   ./bitlist tm 1000000000 ck.bin.fail              rebuild the tape of a saved state, run the machine up to H steps
#include <sys/mman.h>
#include <bits/stdc++.h>
using namespace std;
// The byte version (as in listmachine.cpp and perturb.cpp), for `verify` and for rebuilding the tape (`tm`).
namespace byt {
typedef vector<char> V;
struct St{int k; V w,O,s; int p,r; int zk; }; // k:0=T(w,p,s,r) 1=T2(N=w,O,p,s,r) 2=EO(W=w, zk: 0 pre p, 1 o O p)
static void sx(int q,const V&ws,V&out){out.resize(ws.size());for(size_t i=0;i<ws.size();i++){q^=ws[i];out[i]=q;}}
static int par(int q,const V&ws){for(char a:ws)q^=a;return q;}
// rswL(e, W, xs): returns W (nearest first), e, rest (has) 
static void rswL(int e,const V&W0,const V&xs,V&W,int&eo,bool&has,V&rest){
  V acc; size_t i=0; has=false;
  for(;i<xs.size();i++){int x=xs[i]; if(e&&!x){has=true;break;} e^=x; acc.push_back(e);}
  W.clear(); W.reserve(acc.size()+W0.size()); for(size_t j=acc.size();j-->0;)W.push_back(acc[j]); W.insert(W.end(),W0.begin(),W0.end());
  eo=e; rest.clear(); if(has) rest.assign(xs.begin()+i+1,xs.end());
}
static void canon(St&st){
  if(st.k==1){ size_t z=0; while(z<st.O.size()&&!st.O[z])z++; for(size_t j=0;j<z;j++)st.w.push_back(0); st.O.erase(st.O.begin(),st.O.begin()+z);
    if(st.O.empty()){ if(!st.p){st.k=0;st.p=1;} else {st.w.push_back(0);st.k=0;st.p=0;} } }
  else if(st.k==2&&st.zk==1){ size_t z=0; while(z<st.O.size()&&!st.O[z])z++; for(size_t j=0;j<z;j++)st.w.push_back(0); st.O.erase(st.O.begin(),st.O.begin()+z);
    if(st.O.empty()){ st.zk=0; if(!st.p){st.p=1;} else {st.w.push_back(0);st.p=0;} } }
}
long long danger=0; string dmsg;
// end(W,e,r,Z): returns new state; virtual flag irrelevant
static bool endf(const V&W,int e,int r,int zk,const V&O,int p,St&out){
  if(!e&&!r){ if(zk==0){out={1,V(),W,V(),p,1,0}; return true;} dmsg="A: F reaches blank end inside a crossing"; return false; }
  if(e&&r){ out.k=2; out.w=W; out.zk=zk; out.O=O; out.p=p; out.s.clear(); out.r=0; return true; }
  V W2; W2.push_back(0); W2.insert(W2.end(),W.begin(),W.end());
  if(zk==0){ out={0,W2,V(),V(),p,1,0}; return true;}
  out={1,W2,O,V(),p,1,0}; return true;
}
static bool bounce_plain(const V&w,int p,const V&tail,int r,St&out){
  V t; sx(1,w,t); V xs(t.rbegin(),t.rend()); xs.insert(xs.end(),tail.begin(),tail.end());
  V W,rest; int e; bool has; V W0{0}; rswL(0,W0,xs,W,e,has,rest);
  int p2=p^par(1,w);
  if(has){ out={0,W,V(),rest,p2,r,0}; return true;}
  return endf(W,e,r,0,V(),p2,out);
}
static bool bounce_o(const V&N,const V&O,int p,const V&tail,int r,St&out){
  int q=par(1,N); V O2;
  if(q){ assert(O[0]); O2=O; O2[0]=0; }
  else { V t; sx(0,O,t); V xs(t.rbegin(),t.rend()); V W1,r1; int e1; bool has; V W0{0}; rswL(0,W0,xs,W1,e1,has,r1);
    if(has||e1){ dmsg="even bounce blocked by far part"; return false;}
    p=p^par(0,O); O2=W1; }
  V t; sx(1,N,t); V xs(t.rbegin(),t.rend()); xs.insert(xs.end(),tail.begin(),tail.end());
  V W2,rest; int e2; bool has; rswL(0,V(),xs,W2,e2,has,rest);
  if(has){ out={1,W2,O2,rest,p,r,0}; return true;}
  return endf(W2,e2,r,1,O2,p,out);
}
static bool step1(St&st){ // one list step incl. virtual continuation as in python step()
  canon(st); St out; bool ok;
  if(st.k==0){ V tail{1}; tail.insert(tail.end(),st.s.begin(),st.s.end()); ok=bounce_plain(st.w,st.p,tail,st.r,out);}
  else if(st.k==1){ V tail{1}; tail.insert(tail.end(),st.s.begin(),st.s.end()); ok=bounce_o(st.w,st.O,st.p,tail,st.r,out);}
  else { if(st.zk==0) ok=bounce_plain(st.w,st.p,V(),0,out); else ok=bounce_o(st.w,st.O,st.p,V(),0,out);}
  if(!ok) return false; st=out; canon(st); return true;
}

static bool witness(const V&s){ // 0 then odd run of 1s then 0 or end
  size_t n=s.size(); for(size_t i=0;i<n;i++) if(!s[i]){ size_t j=i+1; while(j<n&&s[j])j++; if(((j-i-1)&1)) return true; i=j-1; }
  return false; }

static const char *M = "1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF";
static void lt(vector<char>&o,int x){ if(x){o.push_back(0);o.push_back(1);} else {o.push_back(1);o.push_back(1);} }
// the configuration cfg (End.lean) of a list state: cells left of the head nearest first, cells from the head on; state E
static void cfgOf(const St&x,V&L,V&R){ L.clear(); R.clear();
  if(x.k==1){ for(char c:x.w) lt(L,c); L.push_back(1); for(char c:x.O) lt(L,c); if(x.p) L.push_back(1); lt(R,0); for(char c:x.s) lt(R,c); if(x.r) R.push_back(1); }
  else if(x.k==0){ for(char c:x.w) lt(L,c); if(x.p) L.push_back(1); lt(R,0); for(char c:x.s) lt(R,c); if(x.r) R.push_back(1); }
  else { for(char c:x.w) lt(L,c); if(x.zk){ L.push_back(1); for(char c:x.O) lt(L,c);} if(x.p) L.push_back(1); R.push_back(1); } }
// run the machine from that configuration: number of steps to a halt, or -1
static long long runTM(const St&x,long long H){ V L,R; cfgOf(x,L,R); long SZ=(long)(L.size()+R.size())*4+(1L<<22);
  vector<unsigned char> t(SZ,0); long h=SZ/2; for(size_t i=0;i<L.size();i++) t[h-1-i]=L[i]; for(size_t i=0;i<R.size();i++) t[h+i]=R[i];
  int s=4; for(long long i=0;i<H;i++){ int c=t[h]; const char*q=M+s*7+c*3; if(q[0]=='-') return i; t[h]=q[0]-'0'; h+=q[1]=='R'?1:-1; s=q[2]-'A'; if(h<1||h>=SZ-1) return -2; } return -1; }

}
typedef uint64_t u64;
int g_hint=0;

static inline u64 rbit(u64 x){ x=__builtin_bswap64(x);
  x=((x>>4)&0x0F0F0F0F0F0F0F0FULL)|((x&0x0F0F0F0F0F0F0F0FULL)<<4);
  x=((x>>2)&0x3333333333333333ULL)|((x&0x3333333333333333ULL)<<2);
  x=((x>>1)&0x5555555555555555ULL)|((x&0x5555555555555555ULL)<<1); return x; }
static inline u64 msk(int m){ return m>=64?~0ULL:((1ULL<<m)-1); }
#ifdef __PCLMUL__
#include <immintrin.h>
static inline u64 pfx(u64 y){ return (u64)_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)y),_mm_set1_epi8((char)0xFF),0)); }   // prefix XOR as a carry-less product by all ones
#else
static inline u64 pfx(u64 y){ y^=y<<1; y^=y<<2; y^=y<<4; y^=y<<8; y^=y<<16; y^=y<<32; return y; }
#endif
#ifdef __AVX512DQ__
// eight words at a time (24 Dec 2026): prefix XOR inside each word, and the carries between the words from the top bits
#ifdef __VPCLMULQDQ__
static inline __m512i pfxv(__m512i y){ const __m512i on=_mm512_set1_epi8((char)0xFF);   // carry-less product by all ones, each word of a pair
  return _mm512_unpacklo_epi64(_mm512_clmulepi64_epi128(y,on,0x00),_mm512_clmulepi64_epi128(y,on,0x01)); }
#else
static inline __m512i pfxv(__m512i y){ y=_mm512_xor_si512(y,_mm512_slli_epi64(y,1)); y=_mm512_xor_si512(y,_mm512_slli_epi64(y,2)); y=_mm512_xor_si512(y,_mm512_slli_epi64(y,4));
  y=_mm512_xor_si512(y,_mm512_slli_epi64(y,8)); y=_mm512_xor_si512(y,_mm512_slli_epi64(y,16)); y=_mm512_xor_si512(y,_mm512_slli_epi64(y,32)); return y; }
#endif
static inline __m512i ld8(const u64*p,int o){ __m512i v0=_mm512_loadu_si512((const void*)p), v1=_mm512_loadu_si512((const void*)(p+1));
  return _mm512_or_si512(_mm512_srl_epi64(v0,_mm_cvtsi32_si128(o)),_mm512_sll_epi64(v1,_mm_cvtsi32_si128(64-o))); }
// lane j gets carry ^ (XOR of the top bits of lanes below j); carry becomes carry ^ (XOR of all eight)
static inline __m512i carryv(__m512i top,int&carry){ unsigned t=_mm512_movepi64_mask(top); unsigned q=t; q^=q<<1; q^=q<<2; q^=q<<4;
  unsigned pe=((q<<1)&0xFF)^(carry?0xFFu:0u); carry^=(q>>7)&1; return _mm512_movm_epi64((__mmask8)pe); }
#endif

struct BV {
  vector<u64> a; size_t base=0, n=0;
  BV(){ a.assign(64,0); base=16*64; }
  // Large lists (over BIGW words, 8 MB) reserve RESW words of address space once and grow in place, touching 1/64 more
  // than they need: no doubling and no copy.  clear() gives the memory back, tighten() the unused top.
  static const size_t BIGW=(size_t)1<<20, RESW=(size_t)1100000000;
  static void grow(vector<u64>&a,size_t need){ if(need>a.capacity()) a.reserve(max(need+need/16,RESW)); a.resize(need); }
  void ensure(size_t bits){ size_t need=(base+bits+128)/64+1; if(base+bits+128>a.size()*64){ if(need>BIGW) grow(a,need+need/64); else a.resize(max(a.size()*2,need),0); } }
  void tighten(){ size_t need=(base+n+128)/64+1; if(a.size()>BIGW&&need<a.size()/8*7){ size_t old=a.size(); a.resize(need+need/64);
      size_t p=((size_t)(a.data()+a.size())+4095)&~(size_t)4095, q=(size_t)(a.data()+old)&~(size_t)4095; if(q>p) madvise((void*)p,q-p,MADV_DONTNEED); } }
  int get(size_t i)const{ size_t g=base+i; return (a[g>>6]>>(g&63))&1; }
  void set(size_t i,int b){ size_t g=base+i; if(b) a[g>>6]|=1ULL<<(g&63); else a[g>>6]&=~(1ULL<<(g&63)); }
  u64 get64(size_t i)const{ size_t g=base+i, w=g>>6; int o=g&63; u64 lo=a[w]>>o; if(o) lo|=a[w+1]<<(64-o); return lo; }
  void clear(){ if(a.size()>BIGW) vector<u64>().swap(a); if(a.size()<64) a.resize(64,0); base=16*64; n=0; }
  void append64(u64 x,int m){ if(m<=0) return; ensure(n+64); x&=msk(m); size_t g=base+n, w=g>>6; int o=g&63;
    a[w]=(a[w]&msk(o))|(x<<o); if(o&&o+m>64) a[w+1]=(a[w+1]&~msk(o+m-64))|(x>>(64-o)); n+=m; }
  void push_back(int b){ append64(b,1); }
  int back()const{ return get(n-1); }
  void pop_back(size_t k){ n-=k; }
  void push_front(int b){ if(base==0){ size_t used=(n+63)/64+2, hw=used>BIGW?used/16:used/2+16; if(a.size()<used+2*hw){ if(used>BIGW) grow(a,used+2*hw); else a.resize(used+2*hw,0); }
      memmove(&a[hw],&a[0],used*8); memset(&a[0],0,hw*8); base=hw*64; } base--; n++; set(0,b); }
  int parity()const{ int q=0; size_t i=0; for(;i+64<=n;i+=64) q^=__builtin_parityll(get64(i)); if(i<n) q^=__builtin_parityll(get64(i)&msk(n-i)); return q; }
  void appendRange(const BV&s,size_t from,size_t to){ for(size_t i=from;i<to;i+=64){ int m=min<size_t>(64,to-i); append64(s.get64(i),m);} }
  // append s[to-1], s[to-2], ..., s[from]
  void appendRev(const BV&s,size_t from,size_t to){ size_t e=to; while(e>from){ int m=min<size_t>(64,e-from); u64 x=s.get64(e-m)&msk(m); append64(rbit(x)>>(64-m),m); e-=m; } }
};

struct BS { int k; BV w,O,s; int p,r,zk; };
string dmsg;

// rswL scan: feeds chunks; out gets the running XOR values; stops where e = 1 meets x = 0.
struct Scan { BV*out; int e; bool stopped=false; size_t pos=0;
  bool feed(u64 x,int m){ x&=msk(m); u64 y=pfx(x); if(e) y=~y; y&=msk(m); u64 hit=y&~x&msk(m);
    if(hit){ int idx=__builtin_ctzll(hit); out->append64(y,idx); pos+=idx; stopped=true; return true; }
    out->append64(y,m); pos+=m; e=(y>>(m-1))&1; return false; } };

static BV AT, NW, NO; // scratch
static void relax(){ for(BV*b:{&AT,&NW,&NO}) if(b->a.size()>BV::BIGW) b->clear(); }   // before a block: no old list in the scratch
static int NT=1; static size_t TH=4096;
// One bounce of the swept part w, fused: A = exclusive running XOR of w from c = cfix ^ parity(w), then the rswL scan of
// A from e = 0 (and of the tail 1 :: s when hasTail).  out must end on a word boundary.  Returns the class (0 no stop,
// 1 stop inside A at where, 2 stop in the tail after popping where letters of s), and sets pw, e.  On class 1, AT holds
// A[where+1 ..) in order.
static vector<int> Bpx, Bpa; static vector<size_t> Bw0, Bw1; static vector<int> Bcc, Bee; static vector<long> Bhit; static vector<u64> Bhcc;
static int scanW(const BV&w,int cfix,BV&out,bool hasTail,const BV&s,size_t&where,int&pw,int&eOut){
  size_t n=w.n, nwd=(n+63)/64; assert((out.base+out.n)%64==0); out.ensure(out.n+n+128); size_t ob=(out.base+out.n)/64;
  int T = nwd>TH ? NT : 1; Bpx.assign(T,0); Bpa.assign(T,0); Bw0.resize(T); Bw1.resize(T); Bcc.resize(T+1); Bee.resize(T+1); Bhit.assign(T,-1); Bhcc.assign(T,0);
  for(int b=0;b<T;b++){ Bw0[b]=nwd*b/T; Bw1[b]=nwd*(b+1)/T; }
  // small lists run without entering a parallel region: its cost alone would be several times the scan's
  auto part1=[&](int b){ size_t L=min(n,Bw1[b]*64)-Bw0[b]*64; u64 am=(L&1)?0xAAAAAAAAAAAAAAAAULL:0x5555555555555555ULL; int px=0,pa=0;
    size_t i=Bw0[b];
#ifdef __AVX512DQ__
    if(T==1){ size_t nf=n/64&~(size_t)7; int o=w.base&63; const u64*wp=w.a.data()+(w.base>>6);   // the XOR of the first nf words of w from one pass over the stored words
      if(nf){ __m512i acc=_mm512_setzero_si512(); for(size_t j=0;j<nf;j+=8) acc=_mm512_xor_si512(acc,_mm512_loadu_si512((const void*)(wp+j)));
        u64 t[8]; _mm512_storeu_si512((void*)t,acc); u64 R=t[0]^t[1]^t[2]^t[3]^t[4]^t[5]^t[6]^t[7]; u64 X=R>>o; if(o) X|=(R^wp[0]^wp[nf])<<(64-o);
        px^=__builtin_parityll(X); pa^=__builtin_parityll(X&am); i=nf; } }
#endif
    for(;i<Bw1[b];i++){ int m=min<size_t>(64,n-i*64); u64 x=w.get64(i*64)&msk(m); px^=__builtin_parityll(x); pa^=__builtin_parityll(x&am); }
    Bpx[b]=px; Bpa[b]=pa; };
  if(T==1) part1(0); else {
    #pragma omp parallel for num_threads(T) schedule(static,1)
    for(int b=0;b<T;b++) part1(b); }
  pw=0; for(int b=0;b<T;b++) pw^=Bpx[b];
  int c=cfix^pw; Bcc[0]=c; Bee[0]=0;
  for(int b=0;b<T;b++){ size_t L=min(n,Bw1[b]*64)-Bw0[b]*64; Bcc[b+1]=Bcc[b]^Bpx[b]; Bee[b+1]=Bee[b]^Bpa[b]^(Bcc[b]&(int)(L&1)); }
  auto part2=[&](int b){ u64 ccm=Bcc[b]?~0ULL:0, eem=Bee[b]?~0ULL:0;
    size_t i=Bw0[b];
#ifdef __AVX512DQ__
    if(T==1){ size_t nf=n/64; int o=w.base&63; int cin=ccm?1:0, ein=eem?1:0; const u64*wp=w.a.data()+(w.base>>6); u64*op=out.a.data()+ob;
      for(;i+8<=nf;i+=8){ __m512i x=ld8(wp+i,o), px=pfxv(x); int c2=cin, e2=ein; __m512i Q=_mm512_xor_si512(px,carryv(px,c2)), a=_mm512_xor_si512(Q,x), pa=pfxv(a);
        __m512i y=_mm512_xor_si512(pa,carryv(pa,e2)); if(_mm512_test_epi64_mask(_mm512_andnot_si512(a,y),_mm512_andnot_si512(a,y))) break;   // a stop in these words: the plain loop finds it
        _mm512_storeu_si512((void*)(op+i),y); cin=c2; ein=e2; }
      ccm=cin?~0ULL:0; eem=ein?~0ULL:0; }
#endif
    for(;i<Bw1[b];i++){ int m=min<size_t>(64,n-i*64); u64 mm=msk(m); u64 x=w.get64(i*64)&mm; u64 Q=pfx(x)^ccm; u64 a=(Q^x)&mm; u64 y=(pfx(a)^eem)&mm;
      out.a[ob+i]=y; u64 hit=y&~a&mm; if(hit){ Bhit[b]=(long)(i*64+__builtin_ctzll(hit)); Bhcc[b]=ccm; break; }
      ccm=((Q>>(m-1))&1)?~0ULL:0; eem=((y>>(m-1))&1)?~0ULL:0; } };
  if(T==1) part2(0); else {
    #pragma omp parallel for num_threads(T) schedule(static,1)
    for(int b=0;b<T;b++) part2(b); }
  for(int b=0;b<T;b++) if(Bhit[b]>=0){ size_t iA=Bhit[b]; out.n+=iA; where=iA;
      // A from the stop word on
      AT.clear(); size_t i0=iA/64; u64 ccm=Bhcc[b];
      for(size_t i=i0;i*64<n;i++){ int m=min<size_t>(64,n-i*64); u64 mm=msk(m); u64 x=w.get64(i*64)&mm; u64 Q=pfx(x)^ccm; u64 a=(Q^x)&mm;
        size_t lo=i*64; if(lo+m>iA+1){ size_t from=iA+1>lo?iA+1-lo:0; AT.append64(a>>from,m-from); } ccm=((Q>>(m-1))&1)?~0ULL:0; }
      return 1; }
  out.n+=n; int e=Bee[T];
  if(!hasTail){ eOut=e; return 0; }
  Scan sc{&out,e}; sc.feed(1,1);
  size_t rem=s.n, used=0;
  while(rem>0){ int m=min<size_t>(64,rem); u64 x=s.get64(rem-m)&msk(m); x=rbit(x)>>(64-m); size_t before=sc.pos;
    if(sc.feed(x,m)){ where=used+(sc.pos-before)+1; return 2; } used+=m; rem-=m; }
  eOut=sc.e; return 0;
}
static void applyRest(BS&st,int cls,size_t where,bool hasTail){
  if(cls==1){ if(hasTail) st.s.push_back(1); else st.s.clear(); st.s.appendRev(AT,0,AT.n); }
  else if(cls==2){ st.s.pop_back(where); }
}
static bool endf(BS&st,BV&W,int e,int r,int zk,int p){
  if(!e&&!r){ if(zk==0){ st.k=1; swap(st.O,W); st.w.clear(); st.s.clear(); st.p=p; st.r=1; st.zk=0; return true;} dmsg="A: F reaches blank end inside a crossing"; return false; }
  if(e&&r){ st.k=2; swap(st.w,W); st.zk=zk; if(!zk) st.O.clear(); st.p=p; st.s.clear(); st.r=0; return true; }
  W.push_back(0); swap(st.w,W); st.s.clear(); st.p=p; st.r=1; st.zk=0;
  if(zk==0){ st.k=0; st.O.clear(); } else st.k=1; return true;
}
static void startOut(BV&o,bool zero){ o.clear(); if(zero){ o.base=16*64-1; o.n=1; o.a[15]&=~(1ULL<<63); } }
static bool bounce_plain(BS&st,bool hasTail,int r){
  startOut(NW,true); size_t where=0; int pw,e=0; int cls=scanW(st.w,1,NW,hasTail,st.s,where,pw,e); int p2=st.p^(1^pw); g_hint=pw;
  if(cls){ applyRest(st,cls,where,hasTail); swap(st.w,NW); st.k=0; st.O.clear(); st.p=p2; st.r=r; st.zk=0; return true; }
  if(hasTail) st.s.clear();
  return endf(st,NW,e,r,0,p2);
}
static bool bounce_o(BS&st,bool hasTail,int r){
  int q=1^st.w.parity(); int p=st.p; bool flip=false; g_hint=0;
  if(q){ assert(st.O.back()); flip=true; }
  else { startOut(NO,true); size_t wh; int po,e1=0; int c1=scanW(st.O,0,NO,false,st.s,wh,po,e1);
    if(c1||e1){ dmsg="even bounce blocked by far part"; return false; } p^=po;  g_hint=po; }
  startOut(NW,false); size_t where=0; int pw,e=0; int cls=scanW(st.w,1,NW,hasTail,st.s,where,pw,e);
  if(!cls && !e && !r){ dmsg="A: F reaches blank end inside a crossing"; return false; }
  if(flip) st.O.set(st.O.n-1,0); else swap(st.O,NO);
  if(cls){ applyRest(st,cls,where,hasTail); swap(st.w,NW); st.k=1; st.p=p; st.r=r; st.zk=0; return true; }
  if(hasTail) st.s.clear();
  return endf(st,NW,e,r,1,p);
}
static size_t tz_back(const BV&v){ size_t z=0; size_t i=v.n; while(i>0){ int m=min<size_t>(64,i); u64 x=v.get64(i-m)&msk(m); x<<= (64-m);
    if(x){ z+=__builtin_clzll(x); return z; } z+=m; i-=m; } return z; }
static void canon(BS&st){
  if(st.k==1||(st.k==2&&st.zk==1)){ size_t z=tz_back(st.O); for(size_t j=0;j<z;j++) st.w.push_front(0); st.O.pop_back(z);
    if(st.O.n==0){ if(st.k==1) st.k=0; else st.zk=0; if(!st.p) st.p=1; else { st.w.push_front(0); st.p=0; } } }
}
static bool step1(BS&st){
  canon(st); bool ok;
  if(st.k==0) ok=bounce_plain(st,true,st.r);
  else if(st.k==1) ok=bounce_o(st,true,st.r);
  else ok = st.zk==0 ? bounce_plain(st,false,0) : bounce_o(st,false,0);
  if(!ok) return false; canon(st); return true;
}
static byt::V toNF(const BV&v){ byt::V o(v.n); for(size_t i=0;i<v.n;i++) o[i]=v.get(v.n-1-i); return o; }
static byt::St toByte(const BS&b){ byt::St s; s.k=b.k; s.w=toNF(b.w); s.O=toNF(b.O); s.s=toNF(b.s); s.p=b.p; s.r=b.r; s.zk=b.zk;
  if(s.k==0){ s.O.clear(); s.zk=0; } if(s.k==1) s.zk=0; if(s.k==2){ s.s.clear(); s.r=0; if(!s.zk) s.O.clear(); } return s; }
static bool sameSt(const byt::St&a,const byt::St&b){ return a.k==b.k&&a.w==b.w&&a.O==b.O&&a.s==b.s&&a.p==b.p&&(a.k==2||a.r==b.r)&&(a.k!=2||a.zk==b.zk); }
static bool witnessTop(const BV&s){ // on s nearest-first: 0 then odd run of 1s then 0 or end
  long n=s.n; for(long i=n-1;i>=0;i--) if(!s.get(i)){ long j=i-1; while(j>=0&&s.get(j)) j--; if(((i-j-1)&1)) return true; i=j+1; } return false; }
static void saveBV(FILE*f,const BV&v){ fwrite(&v.n,8,1,f); for(size_t i=0;i<v.n;i+=64){ u64 x=v.get64(i)&msk(min<size_t>(64,v.n-i)); fwrite(&x,8,1,f);} }
static void loadBV(FILE*f,BV&v){ size_t n; if(fread(&n,8,1,f)!=1) exit(2); v.clear(); for(size_t i=0;i<n;i+=64){ u64 x; if(fread(&x,8,1,f)!=1) exit(2); v.append64(x,min<size_t>(64,n-i)); } }
struct Ctr { long long i=0,k=-1,nw=0,tot=0,eo=0,kinds[3]={0,0,0}; size_t zmax=0; };
static void save(const char*fn,const BS&st,const Ctr&c){ string t=string(fn)+".tmp"; FILE*f=fopen(t.c_str(),"wb"); fwrite(&c,sizeof c,1,f); int h[4]={st.k,st.p,st.r,st.zk}; fwrite(h,sizeof h,1,f);
  saveBV(f,st.w); saveBV(f,st.O); saveBV(f,st.s); fclose(f); rename(t.c_str(),fn); }
static void load(const char*fn,BS&st,Ctr&c){ FILE*f=fopen(fn,"rb"); if(!f) exit(3); if(fread(&c,sizeof c,1,f)!=1) exit(2); int h[4]; if(fread(h,sizeof h,1,f)!=1) exit(2);
  st.k=h[0];st.p=h[1];st.r=h[2];st.zk=h[3]; loadBV(f,st.w); loadBV(f,st.O); loadBV(f,st.s); fclose(f); }


static void startState(BS&st, byt::St&b, char&tmq){
  const char*S=getenv("START"); char X=S?S[0]:'A'; vector<int> W; int p;
  if(X=='A'){W={1,0};p=1;} else if(X=='C'){W={1,0,1,0};p=1;} else if(X=='D'){W={1,0,1,0,0,0};p=0;} else if(X=='E'){W={1,0,1,0,0,0};p=1;}
  else { string spec=S; if(spec[0]=='@'){ ifstream f(spec.substr(1)); getline(f,spec); } // "<letters a/b nearest first>:<p>"
    size_t c=spec.find(':'); if(c==string::npos){ puts("bad START"); exit(1);} for(size_t j=0;j<c;j++) W.push_back(spec[j]=='b'); p=atoi(spec.c_str()+c+1); X='W'; }
  st.k=2; st.w.clear(); st.O.clear(); st.s.clear(); for(size_t j=W.size();j-->0;) st.w.push_back(W[j]); st.p=p; st.r=0; st.zk=0;
  b=byt::St{2,byt::V(W.begin(),W.end()),byt::V(),byt::V(),p,0,0}; tmq=X;
}
int main(int argc,char**argv){
  string mode=argv[1]; long long K=atoll(argv[2]); if(getenv("NT")) NT=atoi(getenv("NT")); if(getenv("TH")) TH=atol(getenv("TH"));
  BS st; byt::St b0; char X; startState(st,b0,X);
  if(mode=="verify"){ byt::St b=b0;
    if(!sameSt(toByte(st),b)){ puts("start differs"); return 1; }
    for(long long i=0;i<K;i++){ bool o1=step1(st), o2=byt::step1(b); if(o1!=o2){ printf("ok differs at %lld\n",i); return 1; } if(!o1){ printf("both fail at %lld\n",i); return 0; }
      if(!sameSt(toByte(st),b)){ printf("state differs at step %lld\n",i); return 1; } }
    printf("verify ok %lld (start %c)\n",K,X); return 0; }
  if(mode=="tmfind"){ // TMM=<machine> TMQ=<start state>: run it from blank tape for H steps; at the first configuration
    // in state E on the last 1 whose left side reads as 2-cell letters (11 = a, 01 = b, nearest first) plus an optional
    // lone 1, take that as list state EO W none p, and from there check every later list state in order (as tmcheck)
    long long H=atoll(argv[3]); const char*M=getenv("TMM"); int s=getenv("TMQ")[0]-'A';
    long SZ=1L<<24; vector<unsigned char> t(SZ,0); long h=SZ/2, lo=h, hi=h; long ones=0; bool have=false; byt::St b; byt::V L,R; long need=-1; long long matched=0,lastStep=-1, firstStep=-1;
    for(long long i=0;i<H;i++){
      if(s==4 && t[h]==1){
        if(!have){ bool rz=true; for(long j=h+1;j<=hi+1;j++) if(t[j]) {rz=false;break;}
          if(rz){ byt::V W; long j=h-1; int pp=0; bool ok=true;
            while(j>=lo-1){ int c1=t[j], c2=t[j-1]; if(c1==0&&c2==0){ break; } if(c2==1){ W.push_back(c1==0?1:0); j-=2; } else { if(c1==1){ pp=1; j-=1; break;} ok=false; break; } }
            for(long q=j;q>=lo-1;q--) if(t[q]) ok=false;
            if(ok&&W.size()>=2){ have=true; b=byt::St{2,W,byt::V(),byt::V(),pp,0,0}; firstStep=i; printf("EO start at machine step %lld: W = ",i); for(char c:W) putchar(c?'b':'a'); printf(" p = %d\n",pp);
              byt::cfgOf(b,L,R); need=0; for(char c:L) need+=c; for(char c:R) need+=c; } } }
        if(have && ones==need){ bool ok=true;
          for(long j=1;j<=h-lo+1&&ok;j++){ int c=(size_t)(j-1)<L.size()?L[j-1]:0; if(t[h-j]!=c) ok=false; }
          for(long j=0;j<=hi-h+1&&ok;j++){ int c=(size_t)j<R.size()?R[j]:0; if(t[h+j]!=c) ok=false; }
          if(ok){ matched++; lastStep=i; if(matched>=K) break; if(!byt::step1(b)){ printf("list fails after %lld matched (machine step %lld): %s\n",matched,i,byt::dmsg.c_str()); if(!getenv("REFIND")) return 1; have=false; need=-1; } else {
            byt::cfgOf(b,L,R); need=0; for(char c:L) need+=c; for(char c:R) need+=c; } } } }
      int c=t[h]; const char*q=M+s*7+c*3; if(q[0]=='-'){ printf("halt at step %lld (matched %lld)\n",i,matched); return 1; }
      int w=q[0]-'0'; ones+=w-c; t[h]=w; h+=q[1]=='R'?1:-1; s=q[2]-'A'; lo=min(lo,h); hi=max(hi,h); if(h<2||h>=SZ-2){ puts("tape"); return 1; } }
    printf("%s from %s: %lld list states matched in order, the first at step %lld, the last at step %lld (of %lld)\n",M,getenv("TMQ"),matched,firstStep,lastStep,H); return 0; }
  if(mode=="ckload"){ // --verify for longrun: the checkpoint loads and its invariants hold
    string d=getenv("LR_CKPT")?getenv("LR_CKPT"):"."; string ckf=d+"/state.bin"; FILE*tf=fopen(ckf.c_str(),"rb"); if(!tf) return 0; fclose(tf);
    Ctr c; load(ckf.c_str(),st,c); bool ok=st.k>=0&&st.k<=2&&(st.p|st.r|st.zk)<=1&&c.i>=0&&c.kinds[0]+c.kinds[1]+c.kinds[2]==c.i&&c.zmax>=st.w.n+st.O.n;
    printf("checkpoint list step %lld: %s\n",c.i,ok?"ok":"BAD"); return ok?0:1; }
  if(mode=="lr"){ // longrun checkpoint contract: state in $LR_CKPT/state.bin, PROGRESS, RESULT; exit 0 when K reached or astep fails
    string d=getenv("LR_CKPT")?getenv("LR_CKPT"):"."; string ckf=d+"/state.bin"; Ctr c; FILE*tf=fopen(ckf.c_str(),"rb"); if(tf){ fclose(tf); load(ckf.c_str(),st,c); }
    auto prog=[&](const char*extra){ string t=d+"/PROGRESS.tmp"; FILE*f=fopen(t.c_str(),"w"); fprintf(f,"start %c list step %lld T %lld T2 %lld EO %lld zone %zu |s| %zu blank-end crossing turns %lld no-witness %lld %s\n",X,c.i,c.kinds[0],c.kinds[1],c.kinds[2],c.zmax,st.s.n,c.tot,c.nw,extra); fclose(f); rename(t.c_str(),(d+"/PROGRESS").c_str()); };
    auto res=[&](const string&line){ string t=d+"/RESULT.tmp"; FILE*f=fopen(t.c_str(),"w"); fputs(line.c_str(),f); fclose(f); rename(t.c_str(),(d+"/RESULT").c_str()); };
    auto tl=chrono::steady_clock::now(); string evs; { FILE*f=fopen((d+"/EVENTS").c_str(),"r"); if(f){ char b[512]; while(fgets(b,512,f)) evs+=b; fclose(f);} }
    for(;c.i<K;c.i++){ long long i=c.i;
      if(st.k==2){ c.eo++; char b[256]; snprintf(b,256,"list step %lld: E reads the last 1, %s, zone %zu letters\n",i,st.zk?"during a crossing":"no crossing",st.w.n); evs+=b; }
      if(!step1(st)){ save((d+"/fail.bin").c_str(),st,c); char b[256]; snprintf(b,256,"DANGER at list step %lld: %s\n",i,dmsg.c_str()); res(evs+b); prog("FAILED"); return 0; }
      c.kinds[st.k]++; c.zmax=max(c.zmax,st.w.n+st.O.n);
      if(st.k==1&&!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; char b[256]; snprintf(b,256,"  no witness: list step %lld, bounce %lld after it, |s| = %zu\n",i,c.k,st.s.n); evs+=b; } }
      if(chrono::duration<double>(chrono::steady_clock::now()-tl).count()>300){ Ctr c2=c; c2.i=i+1; save(ckf.c_str(),st,c2);
        string t=d+"/EVENTS.tmp"; FILE*f=fopen(t.c_str(),"w"); fputs(evs.c_str(),f); fclose(f); rename(t.c_str(),(d+"/EVENTS").c_str()); Ctr cs=c; c=c2; prog(""); c=cs; tl=chrono::steady_clock::now(); } }
    save(ckf.c_str(),st,c); { string t=d+"/EVENTS.tmp"; FILE*f=fopen(t.c_str(),"w"); fputs(evs.c_str(),f); fclose(f); rename(t.c_str(),(d+"/EVENTS").c_str()); }
    char b[128]; snprintf(b,128,"no failure of astep in %lld list steps\n",K); res(evs+b); prog("DONE"); return 0; }
  if(mode=="hashes"){ // print a 64-bit hash of every list state (after canon) for K steps, for orbit-merging tests
    auto hv=[](const BV&v,u64 h){ for(size_t i=0;i<v.n;i+=64){ u64 x=v.get64(i)&msk(min<size_t>(64,v.n-i)); h=(h^x)*0x100000001b3ULL; h^=h>>29; } return (h^v.n)*0x9E3779B97F4A7C15ULL; };
    for(long long i=0;i<K;i++){ canon(st); u64 h=hv(st.w,1); h=hv(st.O,h^st.k); h=hv(st.s,h^(st.p*7+st.r*3+st.zk*11)); printf("%llx %zu\n",(unsigned long long)h,st.w.n+st.O.n+st.s.n); if(!step1(st)){ puts("FAIL"); return 1; } }
    return 0; }
  if(mode=="tmcheck"){ long long H=atoll(argv[3]); byt::St b=b0;
    const char*M=byt::M; long SZ=1L<<24; vector<unsigned char> t(SZ,0); long h=SZ/2, lo=h, hi=h; int s=X-'A'; long ones=0;
    byt::V L,R; byt::cfgOf(b,L,R); long need=0; for(char c:L) need+=c; for(char c:R) need+=c; long long matched=0, lastStep=-1;
    for(long long i=0;i<H;i++){
      if(s==4 && ones==need && t[h]==R[0]){ bool ok=true;
        for(long j=1;j<=h-lo+1&&ok;j++){ int c=(size_t)(j-1)<L.size()?L[j-1]:0; if(t[h-j]!=c) ok=false; }
        for(long j=0;j<=hi-h+1&&ok;j++){ int c=(size_t)j<R.size()?R[j]:0; if(t[h+j]!=c) ok=false; }
        if(ok){ matched++; lastStep=i; if(matched>=K){ break; } if(!byt::step1(b)){ printf("list fails at %lld\n",matched); return 1; }
          byt::cfgOf(b,L,R); need=0; for(char c:L) need+=c; for(char c:R) need+=c; } }
      int c=t[h]; const char*q=M+s*7+c*3; if(q[0]=='-'){ printf("halt at %lld\n",i); return 1; }
      int w=q[0]-'0'; ones+=w-c; t[h]=w; h+=q[1]=='R'?1:-1; s=q[2]-'A'; lo=min(lo,h); hi=max(hi,h); if(h<2||h>=SZ-2){ puts("tape"); return 1; } }
    printf("start %c: %lld list states matched in order, the last at machine step %lld (of %lld run)\n",X,matched,lastStep,H); return 0; }
  const char*ck=argc>3?argv[3]:nullptr; Ctr c; if(argc>4) load(argv[4],st,c);
  auto t0=chrono::steady_clock::now(), tl=t0;
  for(;c.i<K;c.i++){ long long i=c.i;
    if(st.k==2){ c.eo++; c.k=0; printf("step %lld: E reads the last 1, %s, zone %zu letters\n",i,st.zk?"during a crossing":"no crossing",st.w.n); fflush(stdout); }
    byt::St prev; bool small=st.w.n+st.O.n+st.s.n<(1u<<26);
    if(!step1(st)){ printf("DANGER at %lld: %s\n",i,dmsg.c_str()); fflush(stdout);
      if(ck){ save((string(ck)+".fail").c_str(),st,c); } (void)small; return 1; }
    c.kinds[st.k]++; c.zmax=max(c.zmax,st.w.n+st.O.n);
    if(st.k==1&&!st.r){ if(c.k>=0) c.k++; c.tot++; if(!witnessTop(st.s)){ c.nw++; printf("  no witness: step %lld, bounce %lld after it, |s| = %zu\n",i,c.k,st.s.n); } }
    if((i+1)%100000==0||i+1==K){ double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
      printf("%lld steps: T %lld, T2 %lld, EO %lld; largest zone %zu letters; |s| %zu; crossing turns with blank end %lld, without a witness %lld; %.0f s\n",
       i+1,c.kinds[0],c.kinds[1],c.kinds[2],c.zmax,st.s.n,c.tot,c.nw,el); fflush(stdout); }
    if(ck&&chrono::duration<double>(chrono::steady_clock::now()-tl).count()>600){ Ctr c2=c; c2.i=i+1; save(ck,st,c2); tl=chrono::steady_clock::now(); }
  }
  if(ck){ save(ck,st,c); }
}
