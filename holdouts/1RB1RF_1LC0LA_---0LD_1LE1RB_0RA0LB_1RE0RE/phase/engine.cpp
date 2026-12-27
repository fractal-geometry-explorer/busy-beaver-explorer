// Exact phase engine for 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE.
// State = numeric blocks (k_i, b_i), i = 0..n-1 (head first; the last one, the boundary, carries the words `tail`),
// written A_k0 B_b0 x A_k1 B_b1 x ... A_k(n-1) tail.   One phase:
//   head k=3j+r: gain 4j+(r>0); r=0: mode D, else mode H with carry e=r-1
//   other blocks: D: takes c=k from the block before it, gain 2k;  H: k+e=2c+e', takes c, gain 3c, carry e' moves on
//   separator b odd: same mode, next gain += (b-5)/2; even: D->H (e=0, next gain += (b-6)/2), H->D (own gain += e', next += (b-4)/2)
//   new k_i = gain_i - c_(i+1), new b_i = 5
//   first i with new k_i < 0: block i vanishes and the phase stops there (event); i = 0: the next block becomes the head.
// Large blocks (index < m0) advance T phases at a time; everything after them phase by phase; the tail by tokens.h.
#include "tokens.h"
#include "k52.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <ctime>
#include <thread>
#include <immintrin.h>
#include <unistd.h>
#include <signal.h>
typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128; typedef __int128 i128;
typedef vector<u64> Big; static double TT[8]; static double nowt(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static const int T=25; static size_t LIM=60; static int NT=4; static size_t MINQ=64;      // LIM limbs: smaller blocks go phase by phase
#define DIE(...) do{fprintf(stderr,"FATAL phase %lld: ",(long long)phase);fprintf(stderr,__VA_ARGS__);fprintf(stderr,"\n");exit(3);}while(0)
static i64 phase=0;
// ---------- numbers
static void norm(Big&a){while(!a.empty()&&!a.back())a.pop_back();}
static size_t bits(const Big&a){return a.empty()?0:64*a.size()-__builtin_clzll(a.back());}
static u64 modsmall(const Big&a,u64 m){u128 r=0;for(size_t i=a.size();i--;)r=((r<<64)|a[i])%m;return (u64)r;}
static const u64 P=(1ULL<<61)-1;
static u64 redP(u128 x){u64 r=(u64)(x&P)+(u64)(x>>61);r=(r&P)+(r>>61);return r>=P?r-P:r;}
static u64 modP(const Big&a){u64 r=0;for(size_t i=a.size();i--;)r=redP(((u128)r<<3)*1+0+(u128)0+((u128)(a[i]&P))+(a[i]>>61));return r;} // 2^64 = 8 mod P
static double top(const Big&a,int&ex){if(a.empty()){ex=0;return 0;}size_t n=a.size();double d=(double)a[n-1];if(n>1)d+=ldexp((double)a[n-2],-64);int e;d=frexp(d,&e);ex=(int)(64*(n-1))+e;return d;}
static Big fromI(i128 v){Big a;while(v){a.push_back((u64)v);v=(u128)v>>64;}return a;}
static i128 toI(const Big&a){if(a.size()>2||(a.size()==2&&a[1]>>62)){fprintf(stderr,"toI\n");exit(3);}u128 v=0;for(size_t i=a.size();i--;)v=(v<<64)|a[i];return (i128)v;}
// out = (sum a_j * k_j + delta) / 2^h, exact; returns false when negative. |a_j| < 2^30, sum|a_j| <= 2^30
struct Term{const u64*p;size_t n;i64 a;};
static bool kernel(Big&out,const Term*t,int nt,i128 delta,int h){
 size_t L=0;for(int j=0;j<nt;j++)L=max(L,t[j].n); size_t cap=L+2; if(out.size()!=cap)out.resize(cap);
 i128 carry=delta;u64 prev=0,lowlost=0;size_t o=0; alignas(64) i64 lo[8],hi[8];
 u64 maskh=h?((1ULL<<h)-1):0;
 auto emit=[&](u64 limb,size_t l){ if(l==0){lowlost=limb&maskh;} else out[l-1]=h?(prev>>h)|(limb<<(64-h)):prev; prev=limb; };
 const __m512i m32=_mm512_set1_epi64(0xffffffff);
 for(size_t l=0;l<L;l+=8){ __m512i A=_mm512_setzero_si512(),B=A;
  for(int j=0;j<nt;j++){ if(t[j].n<=l)continue; size_t r=t[j].n-l; __m512i x=r>=8?_mm512_loadu_si512(t[j].p+l):_mm512_maskz_loadu_epi64((__mmask8)((1u<<r)-1),t[j].p+l);
    __m512i c=_mm512_set1_epi64(t[j].a<0?-t[j].a:t[j].a); __m512i a=_mm512_mul_epu32(x,c),b=_mm512_mul_epu32(_mm512_srli_epi64(x,32),c);
    if(t[j].a<0){A=_mm512_sub_epi64(A,a);B=_mm512_sub_epi64(B,b);}else{A=_mm512_add_epi64(A,a);B=_mm512_add_epi64(B,b);} }
  _mm512_store_si512(lo,A);_mm512_store_si512(hi,B); size_t e=min<size_t>(8,L-l);
  for(size_t q=0;q<e;q++){ i128 cur=carry+lo[q]+((i128)hi[q]<<32); emit((u64)cur,l+q); carry=cur>>64; } }
 (void)m32;(void)o;
 for(size_t l=L;l<L+2;l++){emit((u64)carry,l);carry>>=64;}
 if(carry<0)return false;
 out[L+1]=h?prev>>h:prev; if(lowlost){fprintf(stderr,"FATAL inexact halving, phase %lld\n",(long long)phase);exit(3);} norm(out);return true; }
// head: out = (sum a_j k_j + delta)/(2^h * d), |a_j| < 2^62
struct HT{const u64*p;size_t n;u64 mag;bool neg;size_t sh;};
static bool kernelHeadT(Big&out,const HT*t,int nt,i128 delta,int h,u64 d){
 size_t L=0;for(int j=0;j<nt;j++)if(t[j].n)L=max(L,t[j].n+t[j].sh); out.assign(L+2,0); i128 carry=delta;  // carry can exceed 128 bits only if nt*2^62*2^64 does
 i128 chi=0; // 192-bit accumulator as (chi, lo)
 for(size_t l=0;l<L+2;l++){ u128 lo=(u128)carry; i64 ext=(i64)(carry<0?-1:0)+0; i64 h3=ext;
   for(int j=0;j<nt;j++)if(l>=t[j].sh&&t[j].n>l-t[j].sh){ u128 p=(u128)t[j].p[l-t[j].sh]*t[j].mag; if(t[j].neg){u128 n=lo-p;if(n>lo)h3--;lo=n;}else{u128 n=lo+p;if(n<lo)h3++;lo=n;} }
   out[l]=(u64)lo; carry=(i128)(((u128)(u64)h3<<64)|(u64)(lo>>64)); }
 (void)chi; if(carry<0)return false; if(carry){fprintf(stderr,"head carry\n");exit(3);}
 if(h){ if(out[0]&((1ULL<<h)-1)){fprintf(stderr,"FATAL inexact head halving\n");exit(3);} for(size_t l=0;l<out.size();l++)out[l]=(out[l]>>h)|(l+1<out.size()?out[l+1]<<(64-h):0); }
 u128 r=0;for(size_t i=out.size();i--;){u128 c=(r<<64)|out[i];out[i]=(u64)(c/d);r=c%d;} if(r){fprintf(stderr,"FATAL inexact head division, phase %lld\n",(long long)phase);exit(3);}
 norm(out);return true; }
static Big lin(const Big&a,i64 x,i128 d){Big o;Term t{a.data(),a.size(),x};if(!kernel(o,&t,1,d,0)){fprintf(stderr,"lin<0\n");exit(3);}return o;}
static bool lin2(Big&o,const Big&a,i64 x,const Big&b,i64 y,i128 d,int h=0){Term t[2]={{a.data(),a.size(),x},{b.data(),b.size(),y}};return kernel(o,t,2,d,h);}
static bool kernelHead(Big&out,const Term*t,int nt,i128 delta,int h,u64 d){ HT q[4]; for(int j=0;j<nt;j++)q[j]={t[j].p,t[j].n,(u64)(t[j].a<0?-t[j].a:t[j].a),t[j].a<0,0}; return kernelHeadT(out,q,nt,delta,h,d); }
// ---------- state
struct Block{Big k;i128 b=5;bool wide=false;Big bb;};              // wide: separator bb (Big) replaces b
static vector<Block> B; static M::W tail_;                          // tail_: words after the boundary's A run
static M tm_;
static size_t kpn_reset=0; static i64 nEvents=0,nHead=0,nFull=0,nTiles=0,nStray=0; static string stop="";
static string wstr(const M::W&w){string s;for(auto&q:w){if(!s.empty())s+=" ";i128 v=q.second;string d;if(!v)d="0";while(v){d+=char('0'+(int)(v%10));v/=10;}reverse(d.begin(),d.end());s+=q.first+d;}return s;}
struct Sep{bool odd;};
static bool sepOdd(const Block&b){return b.wide?(b.bb[0]&1):((u64)b.b&1);}
static bool regular(const Block&b){return !b.wide&&b.b==5;}
struct St{char m;int e;};
// tail phase with a fake head in state (mode,e); returns what it takes from the boundary
static const i128 BIGQ=(i128)1<<100; static M::W tnew;
static int tailPhase(St s,i128&c){ M::W w;int r=s.m=='D'?0:1+s.e; w.push_back({'A',3*BIGQ+r}); w.insert(w.end(),tail_.begin(),tail_.end());
 tm_.start(w);int rc=tm_.phase(tnew); if(rc)return rc; if(tnew.empty()||tnew[0].first!='A')DIE("tail head"); c=4*BIGQ+(r>0)-tnew[0].second; tnew.erase(tnew.begin());return 0; }
// ---------- boundary handling
static void rebalance(){
 const i128 HI=(i128)1<<56,SM=1024;
 while(B.size()>1&&bits(B.back().k)<=58){ Block q=B.back();B.pop_back(); M::W w; if(B.back().wide){ if(bits(B.back().bb)>94)DIE("wide separator at the boundary"); B.back().b=toI(B.back().bb);B.back().wide=false; } if(B.back().b)w.push_back({'B',B.back().b}); w.push_back({'x',1});
   i128 v=toI(q.k); if(v)w.push_back({'A',v}); w.insert(w.end(),tail_.begin(),tail_.end()); M::W z; for(auto&p:w){if(!z.empty()&&z.back().first==p.first)z.back().second+=p.second;else z.push_back(p);} tail_=z; B.back().b=5; }
 // promote: tail_ = W x blk x blk ...
 size_t i=0; vector<pair<i128,i128>> cand; size_t lastpos=0;int lastn=0; i128 w0;
 if(tail_.size()<2||tail_[0].first!='B'||tail_[1].first!='x'||tail_[1].second!=1)goto chk; w0=tail_[0].second;i=2;
 { vector<i128> ks,bs; bs.push_back(w0);
  while(i<tail_.size()){ if(tail_[i].first!='A')break; i128 a=tail_[i].second; if(a<SM)break; ks.push_back(a); if(a>HI){lastn=(int)ks.size();lastpos=i+1;}
    if(i+2<tail_.size()&&tail_[i+1].first=='B'&&tail_[i+2].first=='x'&&tail_[i+2].second==1){bs.push_back(tail_[i+1].second);i+=3;} else break; }
  if(lastn){ B.back().b=bs[0]; for(int q=0;q<lastn;q++){Block b;b.k=fromI(ks[q]);b.b=q+1<lastn?bs[q+1]:(i128)5;B.push_back(b);} tail_.erase(tail_.begin(),tail_.begin()+lastpos); } }
 chk: for(auto&q:tail_)if(q.second>((i128)1<<96))DIE("tail too large: %s",wstr(tail_).c_str()); }
// ---------- one phase on blocks lo..n-1, exact; st0 = state entering block lo (ignored for lo==0, where the head rule starts)
// returns -1 no event, else index of the event; -2 stopped
static vector<St> S;
static vector<u64> kpv; static size_t kpn=0;      // kpv[i] = k_i mod 2^61-1, carried by its own recurrence; valid for i < kpn
static u64 inv2P(u64 x){return x&1?(x+P)>>1:x>>1;}
// maximal run [i,e) of large regular blocks whose new value is clearly positive
static size_t bulkEnd(size_t i,size_t n){ int ea; double x=top(B[i].k,ea); size_t e=i; while(e+2<n&&B[e].k.size()>=LIM&&regular(B[e])){ int eb; double y=top(B[e+1].k,eb); double v=S[e].m=='H'?1.5*x-0.5*ldexp(y,max(-1000,min(1000,eb-ea))):2*x-ldexp(y,max(-1000,min(1000,eb-ea))); if(v<1e-5)break; x=y;ea=eb;e++; } return e; }
// borders of NT ranges of a..b-1 with about equal total length (the front blocks are the longest)
static vector<size_t> shares(size_t a,size_t b,int W){ vector<size_t> c(W+1,b); c[0]=a; size_t tot=0,s=0; for(size_t i=a;i<b;i++)tot+=B[i].k.size()+4; int w=1; for(size_t i=a;i<b&&w<W;i++){ s+=B[i].k.size()+4; while(w<W&&s*W>=tot*w)c[w++]=i+1; } return c; }
static void bulk(size_t a,size_t b){ size_t ke=min(b,kpn); u64 kb=ke<kpn?kpv[ke]:modP(B[ke].k); vector<Big> nb(NT); vector<size_t> cu_=shares(a,b,NT); for(int w=0;w<NT;w++)nb[w]=B[cu_[w+1]].k;
 vector<int> lowbit; St last=S[b]; if(last.m=='H')last.e=(int)((B[b].k[0]+last.e)&1); // state leaving block b
 auto f=[&](int w){ Big out; size_t p=cu_[w],q=cu_[w+1]; for(size_t i=p;i<q;i++){ const Big&nx=i+1<q?B[i+1].k:nb[w]; bool H=S[i].m=='H'; i128 d=0; if(H){ int e0=S[i].e,e1=S[i+1].e,e2=i+1<b?S[i+2].e:last.e; d=3*(e0-e1)-(e1-e2); }
   Term t[2]={{B[i].k.data(),B[i].k.size(),H?3:2},{nx.data(),nx.size(),-1}}; if(!kernel(out,t,2,d,H?1:0)){fprintf(stderr,"FATAL bulk negative\n");exit(3);} B[i].k.swap(out); } };
 vector<thread> th;for(int w=0;w<NT;w++)th.emplace_back(f,w);
 if(S[a].m=='H'){ auto cc=[&](size_t i,u64 k){int e0=S[i].e,e1=i<b?(i+1<=b?(i+1==b+0?S[b].e:S[i+1].e):0):0; if(i==b)e1=last.e; return inv2P(redP((u128)k+e0+P-e1));}; if(a<ke){u64 cu=cc(a,kpv[a]);for(size_t i=a;i<ke;i++){u64 cn=cc(i+1,i+1<ke?kpv[i+1]:kb);kpv[i]=redP((u128)3*cu+P-cn);cu=cn;}} }
 else for(size_t i=a;i<ke;i++)kpv[i]=redP((u128)2*kpv[i]+P-(i+1<ke?kpv[i+1]:kb));
 for(auto&t:th)t.join(); }
static int slowPhase(size_t lo,St st0,i64&lowNeighbour){
 size_t n=B.size(); i128 cs; if(S.size()<n+2)S.resize(n+64);
 bool over=false; Big og;                      // head override after a head death: gain og, state S[0]
 restart: n=B.size();
 int r=0; if(lo==0){ if(!over){ r=(int)modsmall(B[0].k,3); S[0]=r?St{'H',r-1}:St{'D',0}; } } else S[lo]=st0;
 // S[i] = state entering block i (for the head: state leaving it)
 auto leave=[&](size_t i)->St{ if(i==0&&lo==0)return S[0]; St s=S[i]; if(s.m=='H')s.e=(int)(((B[i].k.empty()?0:B[i].k[0])+s.e)&1); return s; };
 for(size_t i=lo;i+1<n;i++){ St s=leave(i); if(!sepOdd(B[i]))s=s.m=='D'?St{'H',0}:St{'D',0}; S[i+1]=s; }
 double y0=nowt(); St out=leave(n-1); int trc=tailPhase(out,cs); TT[3]+=nowt()-y0; bool tused=true;
 Big res;
 for(size_t i=lo;i<n;i++){
  if(lo==0&&i>0&&n>4*LIM&&B[i].k.size()>=LIM&&regular(B[i-1])){ size_t e=bulkEnd(i,n); if(e>i+200){ bulk(i,e); i=e-1; continue; } }
  Block&b=B[i]; bool head=i==0&&lo==0; St en=S[i],le=leave(i);
  i128 d2=0;                                       // delta for the doubled equation 2k' = ...
  if(!head){ if(i>0){ Block&a=B[i-1]; if(!(i==lo)||lo==0){ if(!a.wide){ i128 bo; if((u64)a.b&1)bo=(a.b-5)/2; else bo=en.m=='H'?(a.b-6)/2:(a.b-4)/2; d2+=2*bo; } } } if(en.m=='H')d2+=3*(en.e-le.e); }
  bool last=i+1==n; if(!last&&!sepOdd(b)&&le.m=='H')d2+=2*le.e;   // H->D: the carry stays here (in the tail call it is part of cs)
  i64 kc=en.m=='D'?4:3; Term t[2];int nt=1; 
  if(!last){ St nx=S[i+1],nl=leave(i+1); t[1]={B[i+1].k.data(),B[i+1].k.size(),nx.m=='D'?-2:-1};nt=2; if(nx.m=='H')d2-=nx.e-nl.e; } else { if(trc){ stop=trc==1?"HALT":"TAILSTOP";return -2; } d2-=2*cs; }
  bool ok; const Big*bon=nullptr; if(!head&&i>lo&&B[i-1].wide)bon=&B[i-1].bb;
  Big bonus; if(bon){ i64 sub=sepOdd(B[i-1])?5:(en.m=='H'?6:4); Term q{bon->data(),bon->size(),1}; if(!kernel(bonus,&q,1,-(i128)sub,1))DIE("bonus"); }
  if(head){ if(!over){ t[0]={b.k.data(),b.k.size(),8}; if(nt==2)t[1].a*=3; ok=kernelHead(res,t,nt,3*d2-8*(i128)r+6*(r>0),1,3); }
            else { t[0]={og.data(),og.size(),2}; ok=kernel(res,t,nt,d2,1); } }
  else { t[0]={b.k.data(),b.k.size(),kc}; Term t3[3]={t[0],{bonus.data(),bonus.size(),2},t[1]}; if(nt==1)t3[2].n=0; ok=kernel(res,t3,3,d2,1); }
  if(ok){ b.k.swap(res); if(lo==0&&i<kpn)kpv[i]=modP(b.k); if(head&&over){} if(i>lo){B[i-1].b=5;B[i-1].wide=false;} continue; }
  // event at i
  if(last)DIE("boundary died"); nEvents++;
  Big p; if(head){ if(!over){Term q{b.k.data(),b.k.size(),4}; if(!kernelHead(p,&q,1,-(i128)4*r+3*(r>0),0,3))DIE("p");} else p=og; if(!sepOdd(b)&&le.m=='H')p=lin(p,1,le.e); }
  else { Term q[2]={{b.k.data(),b.k.size(),kc},{bonus.data(),bonus.size(),2}}; i128 dd=0; if(!B[i-1].wide){i128 bo; if((u64)B[i-1].b&1)bo=(B[i-1].b-5)/2;else bo=en.m=='H'?(B[i-1].b-6)/2:(B[i-1].b-4)/2;dd+=2*bo;} if(en.m=='H')dd+=3*(en.e-le.e); if(!sepOdd(b)&&le.m=='H')dd+=2*le.e; if(!kernel(p,q,2,dd,1))DIE("p2"); }
  if(bits(p)<8)DIE("event with a very small block at %zu of %zu",i,n);
  St nx=S[i+1]; if(b.wide)DIE("event on a wide separator at %zu",i); i128 bi=b.b; bool odd=(u64)bi&1; Big nk;
  // tie test: new k_i in -4..-1
  { Big c; Term q{B[i+1].k.data(),B[i+1].k.size(),nx.m=='D'?2:1}; St nl=leave(i+1); if(!kernel(c,&q,1,nx.m=='H'?nx.e-nl.e:0,1))DIE("c"); Big df; if(!lin2(df,c,1,p,-1,-5))DIE("near tie at %zu of %zu (sizes %zu %zu bits)",i,n,bits(b.k),bits(B[i+1].k)); }
  if(!head){ if(i==lo)DIE("event at the first slow block");
   Big bn; if(nx.m=='D'){ bn=lin(p,4,18+(odd?bi-5:bi-4)); if(!lin2(nk,B[i+1].k,1,p,-1,-3))DIE("lost"); } else { bn=lin(p,6,25+(odd?bi-5:bi-6)); if(!lin2(nk,B[i+1].k,1,p,-2,-6+nx.e))DIE("lost"); }
   B[i-1].wide=true;B[i-1].bb=bn; if(bn.size()==1){B[i-1].wide=false;B[i-1].b=bn[0];}
   B[i+1].k.swap(nk); B.erase(B.begin()+i); if(lo==0)kpn=min(kpn,i); return (int)i; }
  // head death: block 1 becomes the head with a known gain
  nHead++; i128 bon1=odd?(bi-5)/2:(nx.m=='D'?(bi-4)/2:(bi-6)/2);
  if(nx.m=='D'){ if(!lin2(nk,B[1].k,1,p,-1,-3))DIE("hlost"); } else if(!lin2(nk,B[1].k,1,p,-2,-6+nx.e))DIE("hlost");
  { int r3=(int)modsmall(nk,3); i128 cst; St ns; if(nx.m=='D'){ cst=6+(r3==2?3:0); ns=r3==0?St{'H',0}:r3==1?St{'H',1}:St{'D',0}; } else { cst=9+(r3==0?1:2); ns=r3==0?St{'D',0}:r3==1?St{'H',0}:St{'H',1}; }
    // gain = (2|3) p + 4 (nk - r3)/3 + cst + bon1
    Term q[2]={{nk.data(),nk.size(),4},{p.data(),p.size(),nx.m=='D'?6:9}}; Big g; if(!kernelHead(g,q,2,-(i128)4*r3+3*(cst+bon1),0,3))DIE("g"); og=g; S[0]=ns; over=true; }
  B.erase(B.begin()); if(kpn){kpv.erase(kpv.begin());kpn--;} goto restart; }
 (void)tused;(void)lowNeighbour; tail_=tnew; for(auto&q:tail_)if(q.first=='t'||q.first=='z'){nStray++;printf("stray 2 after phase %lld: tail %s\n",(long long)phase+1,wstr(tail_).c_str());fflush(stdout);break;}
 return -1; }
// ---------- tiles of T phases on the blocks below m0
static size_t m0=0; static int tt=0; static vector<Big> S0;          // S0: blocks m0..m0+T at the start of the tile
static vector<u64> lo_,kp; static vector<double> ap,ap2,ff; static vector<i64> De,De2; static vector<signed char> E,Eo; static vector<u64> c_;
static vector<u64> md; static const u64 M3=7625597484987ULL;         // 3^27
static int hh; static i64 co[T+2]; static i128 hc[T+2]; static i128 hd; static char modes[T];
static void openTile(){ size_t n=B.size(); m0=0;tt=0; size_t q=n; while(q>0&&B[q-1].k.size()<LIM)q--; if(n<(size_t)T+4){return;} q=min(q,n-1-(T+2)); if(q<max(MINQ,(size_t)T+2))return;
 for(size_t i=0;i<q+T+2&&i<n;i++)if(!regular(B[i])&&i+1<n)return;     // an unusual separator nearby: single phases
 m0=q; S0.resize(T+1); for(int j=0;j<=T;j++)S0[j]=B[m0+j].k;
 lo_.resize(m0+2);ap.resize(m0+2);ap2.resize(m0+2);ff.resize(m0+2);De.assign(m0+T+2,0);De2.assign(m0+T+2,0);E.assign(m0+T+4,0);  // constants and carries also for the T blocks behind
 c_.resize(m0+2); size_t old=kp.size();(void)old;
 vector<int> ex(m0+1); for(size_t i=0;i<=m0;i++){lo_[i]=B[i].k[0];ap[i]=top(B[i].k,ex[i]);} for(size_t i=0;i<m0;i++)ff[i]=ldexp(1.0,max(-1000,min(1000,ex[i+1]-ex[i])));
 md.resize(T+3); for(int i=0;i<=T+1&&i<(int)m0;i++)md[i]=modsmall(B[i].k,M3);
 hh=0; memset(co,0,sizeof co);co[0]=1; memset(hc,0,sizeof hc);hc[0]=1;hd=0; }
static void par(const vector<size_t>&c,void(*f)(size_t,size_t,int)){ vector<thread> th;for(int w=0;w<NT;w++)th.emplace_back(f,c[w],c[w+1],w);for(auto&t:th)t.join(); }
static vector<vector<Big>> bc;
static u64 rot=0;
// The tile on blocks a..b-1, slice by slice: SD digits of every block, then the next SD digits, so that the tt+1 inputs of a
// step stay in the cache. A slice border is a word border (SD is a multiple of 512). Results are written in place: a slice writes
// only words below its own end, and the later inputs of the same slice are already unpacked in the ring.
static const size_t SD=4096;
struct Cur{ u64 hp,qp; i64 c; size_t nd,G; bool done; u64 last[16]; };   // carries and the last 16 digits between slices
static void tileRange(size_t a,size_t b,int w){ vector<Big>&nx=bc[w]; a=max<size_t>(a,1); if(a>=b)return; const int c=tt+1,nt=tt+1; const u64 M=K52::M; const K52::Tab&tb=K52::tab();
 auto src=[&](size_t q)->const u64*{return q<b?B[q].k.data():nx[q-b].data();};
 size_t m=b-a; vector<Cur> cu(m); vector<size_t> n0(m+tt),nd(m+tt); for(size_t q=0;q<m+tt;q++){n0[q]=q<m?B[a+q].k.size():nx[q-m].size();nd[q]=(64*n0[q]+51)/52;}
 size_t Gm=0; for(size_t i=0;i<m;i++){ Cur&u=cu[i]; memset(&u,0,sizeof u); size_t L=0; for(int j=0;j<nt;j++)L=max(L,nd[i+j]); u.G=(L+7)/8; Gm=max(Gm,u.G); size_t cap=(8*(u.G+1)*52/64+15)/8*8+8; Big&k=B[a+i].k; if(k.capacity()<cap)k.reserve(cap+cap/32); k.resize(cap); }
 vector<K52::V> rg(c,K52::V(SD+16)); vector<size_t> gg(c); K52::V buf(SD+64); u64*dg=buf.data()+16; const __m512i mm=_mm512_set1_epi64(M),nm=_mm512_set1_epi64(~M);
 __m512i co5[T+2]; for(int j=0;j<nt;j++)co5[j]=_mm512_set1_epi64((u64)(co[j]<0?-co[j]:co[j]));
 auto fail=[&](const char*e,size_t i){fprintf(stderr,"FATAL tile %s at block %zu, phase %lld\n",e,a+i,(long long)phase);exit(3);};
 for(size_t l0=0;l0<8*(Gm+1);l0+=SD){ const size_t l1=l0+SD,W0=l0*52/64,W1=l1*52/64;
  auto load=[&](size_t q){ size_t z=q%c; if(nd[q]<=l0){gg[z]=0;return;} size_t d=min(nd[q],l1)-l0,words=min(n0[q]-W0,W1-W0); K52::unpack(rg[z],src(a+q)+W0,words); gg[z]=(d+7)/8; };
  for(size_t q=0;q<(size_t)tt;q++)load(q);
  for(size_t i=0;i<m;i++){ load(i+tt); Cur&u=cu[i]; if(u.done)continue; const u64*p[T+1]; size_t gn[T+1],g0=SD/8; for(int j=0;j<nt;j++){size_t z=(i+j)%c;p[j]=rg[z].data();gn[j]=gg[z];g0=min(g0,gn[j]);}
   const size_t ge=min<size_t>(SD/8,u.G+1-l0/8); const bool fin=l0/8+ge==u.G+1; g0=min(g0,ge);
   __m512i hp=_mm512_maskz_set1_epi64(128,u.hp),qp=_mm512_maskz_set1_epi64(128,u.qp); __mmask8 bad=0; memcpy(dg-16,u.last,128);
   const i64 delta=l0?0:De[a+i];
   auto put=[&](size_t g,__m512i A,__m512i Bh){ __m512i d=_mm512_add_epi64(A,_mm512_alignr_epi64(Bh,hp,7)); hp=Bh; if(!g)d=_mm512_add_epi64(d,_mm512_maskz_set1_epi64(1,delta));
     __m512i q=_mm512_srai_epi64(d,52); d=_mm512_add_epi64(_mm512_and_si512(d,mm),_mm512_alignr_epi64(q,qp,7)); qp=q; bad|=_mm512_test_epi64_mask(d,nm); _mm512_storeu_si512(dg+8*g,d); };
   size_t g=0; const __m512i zz=_mm512_setzero_si512();
   for(;g<g0;g++){ __m512i A=zz,Bb=zz,C=zz,D=zz; for(int j=0;j<nt;j+=2){__m512i x=_mm512_loadu_si512(p[j]+8*g);A=_mm512_madd52lo_epu64(A,x,co5[j]);Bb=_mm512_madd52hi_epu64(Bb,x,co5[j]);} for(int j=1;j<nt;j+=2){__m512i x=_mm512_loadu_si512(p[j]+8*g);C=_mm512_madd52lo_epu64(C,x,co5[j]);D=_mm512_madd52hi_epu64(D,x,co5[j]);} put(g,_mm512_sub_epi64(A,C),_mm512_sub_epi64(Bb,D)); }
   for(;g<ge;g++){ __m512i A=zz,Bb=zz,C=zz,D=zz; for(int j=0;j<nt;j++){ if(g>=gn[j])continue; __m512i x=_mm512_loadu_si512(p[j]+8*g); if(j&1){C=_mm512_madd52lo_epu64(C,x,co5[j]);D=_mm512_madd52hi_epu64(D,x,co5[j]);}else{A=_mm512_madd52lo_epu64(A,x,co5[j]);Bb=_mm512_madd52hi_epu64(Bb,x,co5[j]);} } put(g,_mm512_sub_epi64(A,C),_mm512_sub_epi64(Bb,D)); }
   const size_t dn=8*ge; if(bad||u.c){ i64 cy=u.c; for(size_t z=0;z<dn;z++){i64 v=(i64)dg[z]+cy;dg[z]=(u64)v&M;cy=v>>52;} u.c=cy; }
   if(!l0&&hh&&(dg[0]&((1ULL<<hh)-1)))fail("inexact halving",i);
   u64*out=B[a+i].k.data(); size_t wo=l0?W0-8:0,wn=W1-8;
   if(fin){ if(u.c||dg[dn-1]>>51)fail("negative",i); memset(dg+dn,0,16*8); wn=((52*(l0+dn)-hh+63)/64+7)/8*8; }
   else { u.hp=((u64*)&hp)[7];u.qp=((u64*)&qp)[7]; memcpy(u.last,dg+SD-16,128); }
   const size_t top=l0+dn+16; // digits below top can be read
   for(size_t x=wo;x<wn;x+=8){ size_t bit=64*x+hh,j=bit/52;int o=bit%52; const u64*e=dg+((ptrdiff_t)j-(ptrdiff_t)l0); __m512i X=j+8<=top?_mm512_loadu_si512(e):zz,Y=j+16<=top?_mm512_loadu_si512(e+8):j+8<top?_mm512_maskz_loadu_epi64((__mmask8)((1u<<(top-j-8))-1),e+8):zz;
     _mm512_storeu_si512(out+x,_mm512_or_si512(_mm512_srlv_epi64(_mm512_permutex2var_epi64(X,tb.pi0[o],Y),tb.ps0[o]),_mm512_or_si512(_mm512_sllv_epi64(_mm512_permutex2var_epi64(X,tb.pi1[o],Y),tb.ps1[o]),_mm512_sllv_epi64(_mm512_permutex2var_epi64(X,tb.pi2[o],Y),tb.ps2[o])))); }
   if(fin){ u.done=true; Big&k=B[a+i].k; k.resize(wn); norm(k); } } }
 for(size_t i=a;i<b;i++)if(i%8==rot%8&&modP(B[i].k)!=kpv[i]){fprintf(stderr,"FATAL checksum mismatch at block %zu, phase %lld\n",i,(long long)phase);exit(3);} }
static i64 nSingle=0;  static double T1=0,T2=0,T3=0; 
static void closeTile(){ if(!m0){return;} if(!tt){m0=0;return;} nTiles++; double tq=nowt();
 // head first (needs old values), stored aside
 Big hnew; { HT t[2*T+2]; int nt=0; for(int j=0;j<=tt;j++){u128 a=hc[j]<0?-hc[j]:hc[j]; t[nt++]={B[j].k.data(),B[j].k.size(),(u64)a,hc[j]<0,0}; if(a>>64)t[nt++]={B[j].k.data(),B[j].k.size(),(u64)(a>>64),hc[j]<0,1};} u64 d=1;for(int q=0;q<tt;q++)d*=3; if(!kernelHeadT(hnew,t,nt,hd,hh,d)){fprintf(stderr,"FATAL negative head\n");exit(3);} }
 bc.assign(NT,{}); size_t n=m0; int W=n<2000?1:NT; vector<size_t> cut=shares(0,n,W); for(int w=0;w<W;w++){ size_t b=cut[w+1]; for(int j=0;j<=tt;j++){size_t q=b+j; bc[w].push_back(q<m0?B[q].k:S0[q-m0]);} }
 // each range needs, past its end, the old values of the next range: copied in bc before any thread writes
 if(W==1)tileRange(0,n,0);else par(cut,tileRange);
 B[0].k.swap(hnew);
 if(rot%8==0&&modP(B[0].k)!=kpv[0]){fprintf(stderr,"FATAL checksum mismatch at the first block\n");exit(3);} rot++;
 T1+=nowt()-tq;
 // low bits of the tracked copies must agree too
 for(size_t i=0;i<m0;i++)if((B[i].k[0]^lo_[i])&0xffffffffULL){fprintf(stderr,"FATAL low word mismatch at block %zu phase %lld\n",i,(long long)phase);exit(3);}
 m0=0;tt=0; }
static const u64 INV3=0xAAAAAAAAAAAAAAABULL;
// one phase inside the tile; false = an event is near, nothing changed
static bool tilePhase(){ double z0=nowt(),z1;
 u64 k0=lo_[0]; int r=(int)(md[0]%3); char m=r?'H':'D'; size_t q=m0; int ex; double nb=0; { double x=top(B[q].k,ex); int e0; double y=top(B[q-1].k,e0);(void)y; nb=ldexp(x,max(-1000,min(1000,ex-e0))); }
 // ap of block m0-1 is relative to its exponent at the start of the tile; ff[m0-1] was set with block m0's exponent then
 { int e1; top(S0[0],e1); nb=ldexp(top(B[q].k,ex),max(-1000,min(1000,ex-e1))); ap[m0]=nb; }
 double mn=1e300; if(m=='H'){ for(size_t i=1;i<m0;i++){double v=1.5*ap[i]-0.5*ff[i]*ap[i+1];ap2[i]=v;mn=min(mn,v);} ap2[0]=4.0/3*ap[0]-0.5*ff[0]*ap[1]; } else { for(size_t i=1;i<m0;i++){double v=2*ap[i]-ff[i]*ap[i+1];ap2[i]=v;mn=min(mn,v);} ap2[0]=4.0/3*ap[0]-ff[0]*ap[1]; }
 mn=min(mn,ap2[0]); if(mn<1e-5)return false;
 { int ea,eb; double x=top(B[q].k,ea),y=top(B[q+1].k,eb); y=ldexp(y,max(-1000,min(1000,eb-ea))); if((m=='H'?1.5*x-0.5*y:2*x-y)<1e-5)return false; } 
 // carries: E[i] = carry entering block i, E[1] from the head
 int e=0; u64 kn=B[m0].k[0];
 if(m=='H'){ e=r-1; E[1]=e; for(size_t i=1;i<m0;i++){u64 s=lo_[i]+e;e=s&1;c_[i]=s>>1;E[i+1]=e;} { u64 s=kn+e; E[m0+1]=s&1; c_[m0]=s>>1; } }
 // slow part
 St en=m=='H'?St{'H',e}:St{'D',0}; i64 dummy=0; size_t before=B.size();(void)before; u64 slow0p=modP(B[m0].k);
 z1=nowt();TT[0]+=z1-z0; int ev=slowPhase(m0,en,dummy); z0=nowt();TT[1]+=z0-z1; if(ev==-2)return true;
 ap.swap(ap2); size_t mx=m0+T; if(m=='H')for(size_t i=m0;i<=mx+1;i++)E[i]=S[i].e;
 // exact small data
 i64 pw=1LL<<hh; 
 if(m=='H'){ // 2k' = 3k - k+ + 3(E_i-E_{i+1}) - (E_{i+1}-E_{i+2})
  for(size_t i=1;i<mx;i++)De2[i]=3*De[i]-De[i+1]+pw*(3*(E[i]-E[i+1])-(E[i+1]-E[i+2]));
  // head: 6k0' = 8k0 - 8r + 6 - 3(k1 + E1 - E2);  K0 = 2^h 3^t k0
  u64 p3=1;for(int z=0;z<tt;z++)p3*=3; hd=8*hd-(i128)3*p3*De[1]+(i128)pw*p3*(6-8*r-3*(E[1]-E[2]));
  { i128 nh[T+2]={0}; for(int j=0;j<=tt+1;j++)nh[j]=8*(j<=tt?hc[j]:0)-(i128)(3*p3)*(j?co[j-1]:0); memcpy(hc,nh,sizeof nh); }
  for(int j=tt+1;j>=0;j--)co[j]=3*(j<=tt?co[j]:0)-(j?co[j-1]:0);
  { u64 r0=kpv[0]; u64 c1=inv2P(redP((u128)kpv[1]+E[1]+P-E[2])); static const u64 i3=redP((u128)((2*(u128)P+1)/3)); u64 g=redP((u128)redP((u128)(r0+P-r)*i3)*4+1); 
    u64 cur=c1; for(size_t i=1;i<m0;i++){ u64 cn=inv2P(redP((u128)(i+1<m0?kpv[i+1]:slow0p)+E[i+1]+P-E[i+2])); kpv[i]=redP((u128)3*cur+P-cn); cur=cn; } kpv[0]=redP((u128)g+P-c1); }
  { i64 lim=min<i64>(T-tt,(i64)m0-1); u64 half=(M3+1)/2; auto cm=[&](i64 i){return (u64)((u128)((md[i]+E[i]+M3-E[i+1])%M3)*half%M3);}; u64 n0=(md[0]-r)/3*4+1; u64 c1=cm(1); md[0]=(n0+M3-c1)%M3; for(i64 i=1;i<=lim;i++){ if(i+1<=T+1&&i+1<(i64)m0){u64 cn=cm(i+1);md[i]=(3*c1+M3-cn)%M3;c1=cn;} } }
  { u64 g=(k0-r)*INV3*4+1; lo_[0]=g-c_[1]; for(size_t i=1;i<m0;i++)lo_[i]=3*c_[i]-c_[i+1]; }
  hh++;
 } else {
  for(size_t i=1;i<mx;i++)De2[i]=2*De[i]-De[i+1];
  u64 p3=1;for(int z=0;z<tt;z++)p3*=3; hd=4*hd-(i128)3*p3*De[1];
  { i128 nh[T+2]={0}; for(int j=0;j<=tt+1;j++)nh[j]=4*(j<=tt?hc[j]:0)-(i128)(3*p3)*(j?co[j-1]:0); memcpy(hc,nh,sizeof nh); }
  for(int j=tt+1;j>=0;j--)co[j]=2*(j<=tt?co[j]:0)-(j?co[j-1]:0);
  { static const u64 i3=redP((u128)((2*(u128)P+1)/3)); u64 g=redP((u128)redP((u128)kpv[0]*i3)*4); u64 k1=kpv[1]; for(size_t i=1;i<m0;i++){u64 nx=i+1<m0?kpv[i+1]:slow0p; kpv[i]=redP((u128)2*kpv[i]+P-nx);} kpv[0]=redP((u128)g+P-k1); }
  { i64 lim=min<i64>(T-tt,(i64)m0-1); u64 k1=md[1]; md[0]=(md[0]/3*4+M3-k1)%M3; for(i64 i=1;i<=lim;i++)if(i+1<=T+1&&i+1<(i64)m0)md[i]=(2*md[i]+M3-md[i+1])%M3; }
  { u64 g=k0*INV3*4,k1=lo_[1]; lo_[0]=g-k1; for(size_t i=1;i<m0;i++)lo_[i]=2*lo_[i]-(i+1<m0?lo_[i+1]:kn); }
 }
 z1=nowt();TT[2]+=z1-z0; De.swap(De2); De[mx]=0;De[0]=0; tt++;
 // an event close behind the tile, or a full tile: finish it
 if(tt==T||(ev>=0&&(size_t)ev<m0+T+3))closeTile();
 else for(size_t i=m0;i<m0+T+2&&i+1<B.size();i++)if(!regular(B[i])){closeTile();break;}
 return true; }
// ---------- files
// A state is a set of files <name>.000, <name>.001, ... of at most PART bytes (the project folder refuses very large files).
static const size_t PART=128u<<20;
struct Out{string base;int i=0;size_t n=0;FILE*f=0; string nm(int j){char z[8];snprintf(z,8,".%03d",j);return base+z;}
 void open1(){string t=nm(i)+".tmp";f=fopen(t.c_str(),"wb");if(!f){perror(t.c_str());exit(3);}n=0;}
 void shut(){if(!f)return;if(fflush(f)||fsync(fileno(f))||fclose(f)){fprintf(stderr,"write error\n");exit(3);}f=0;i++;}
 void put(const void*p,size_t m){const char*q=(const char*)p;while(m){if(!f)open1();size_t k=min(m,PART-n);if(fwrite(q,1,k,f)!=k){fprintf(stderr,"write error\n");exit(3);}n+=k;q+=k;m-=k;if(n==PART)shut();}}
 void done(){shut();for(int j=0;j<i;j++){string a=nm(j);if(rename((a+".tmp").c_str(),a.c_str())){perror("rename");exit(3);}}for(int j=i;!unlink(nm(j).c_str());j++);} };
struct In{string base;int i=0;FILE*f=0; bool next(){if(f)fclose(f);char z[8];snprintf(z,8,".%03d",i++);f=fopen((base+z).c_str(),"rb");return f;}
 void get(void*p,size_t m){char*q=(char*)p;while(m){size_t k=fread(q,1,m,f);q+=k;m-=k;if(m&&!next()){fprintf(stderr,"read error\n");exit(3);}}} };
static void save(const char*fn){ Out f;f.base=fn; u64 h[8]={0x4337454E47303031ULL,(u64)phase,B.size(),tail_.size(),(u64)nEvents,(u64)nHead,(u64)nStray,(u64)nTiles};f.put(h,64); u64 ck=0;
 for(auto&b:B){u64 x[4]={b.k.size(),(u64)b.b,(u64)(b.b>>64),b.wide?b.bb.size()+1:0};f.put(x,32);f.put(b.k.data(),8*b.k.size());if(b.wide)f.put(b.bb.data(),8*b.bb.size());ck=redP((u128)ck*1000003+modP(b.k));}
 for(auto&q:tail_){u64 x[3]={(u64)q.first,(u64)q.second,(u64)(q.second>>64)};f.put(x,24);} f.put(&ck,8);f.done(); }
static bool load(const char*fn){ In f;f.base=fn;if(!f.next())return false;u64 h[8];f.get(h,64);if(h[0]!=0x4337454E47303031ULL)DIE("bad file");phase=h[1];B.assign(h[2],{});tail_.clear();nEvents=h[4];nHead=h[5];nStray=h[6];nTiles=h[7];u64 ck=0;
 for(auto&b:B){u64 x[4];f.get(x,32);b.k.resize(x[0]);b.b=(i128)(((u128)x[2]<<64)|x[1]);f.get(b.k.data(),8*x[0]);if(x[3]){b.wide=true;b.bb.resize(x[3]-1);f.get(b.bb.data(),8*b.bb.size());}ck=redP((u128)ck*1000003+modP(b.k));}
 for(u64 i=0;i<h[3];i++){u64 x[3];f.get(x,24);tail_.push_back({(char)x[0],(i128)(((u128)x[2]<<64)|x[1])});} u64 c2;f.get(&c2,8);if(c2!=ck)DIE("checksum of the state file");fclose(f.f);return true; }
// text state: line "phase n", then n lines "hex b", then the tail words
static void loadText(const char*fn){ FILE*f=fopen(fn,"r");long long p;size_t n;if(!f||fscanf(f,"%lld %zu",&p,&n)!=2)DIE("text");phase=p; static char s[1<<22]; for(size_t i=0;i<n;i++){long long b;if(fscanf(f,"%s %lld",s,&b)!=2)DIE("t");Block q;q.b=b;size_t L=strlen(s);for(size_t e=L;e>0;){size_t a=e>16?e-16:0;string z(s+a,e-a);q.k.push_back(strtoull(z.c_str(),0,16));e=a;}norm(q.k);B.push_back(q);}
 while(fscanf(f,"%s",s)==1)tail_.push_back({s[0],(i128)atoll(s+1)});fclose(f); }
static void dump(){ printf("%lld %zu\n",(long long)phase,B.size());for(auto&b:B){ bool z=true;for(size_t i=b.k.size();i--;){if(z){printf("%llx",(unsigned long long)b.k[i]);z=false;}else printf("%016llx",(unsigned long long)b.k[i]);} if(b.wide){printf(" w");for(size_t i=b.bb.size();i--;)printf(i+1==b.bb.size()?"%llx":"%016llx",(unsigned long long)b.bb[i]);printf("\n");}else printf(" %lld\n",(long long)b.b);}printf("%s\n",wstr(tail_).c_str()); }
static volatile sig_atomic_t term=0; static void onterm(int){term=1;}
int main(int c,char**v){ // engine start.txt target [dump]   |  with LR_CKPT set: checkpoints there
 // at a halt the files final.* are a mixed state: the blocks behind the tile are already one phase further (rerun to the last phase for a clean one)
 signal(SIGTERM,onterm); const char*ck=getenv("LR_CKPT");i64 target=atoll(v[2]); bool dmp=c>3&&!strcmp(v[3],"dump"); if(getenv("NT"))NT=atoi(getenv("NT")); if(getenv("MINQ"))MINQ=atoi(getenv("MINQ")); if(getenv("LIM"))LIM=atoi(getenv("LIM")); double every=getenv("CKSEC")?atof(getenv("CKSEC")):600;
 string cf=ck?string(ck)+"/state":""; if(!ck||!load(cf.c_str()))loadText(v[1]); rebalance();
 auto now=[]{timespec t;clock_gettime(CLOCK_REALTIME,&t);return t.tv_sec+1e-9*t.tv_nsec;}; double t0=now(),ts=t0,tp=t0;i64 p0=phase; i64 rep=0;
 auto progress=[&](const char*w){ size_t L=0;for(auto&b:B)L+=b.k.size(); char s[600];snprintf(s,600,"phase %lld, %zu blocks, first block %zu bits, %zu MB, %lld blocks vanished, %lld first blocks replaced, %lld stray 2s, %.0f phases/s %s",(long long)phase,B.size(),bits(B[0].k),L*8>>20,(long long)nEvents,(long long)nHead,(long long)nStray,(phase-p0)/max(1e-9,now()-t0),w);
   printf("%s\n",s);fflush(stdout); if(ck&&*w){string f=string(ck)+"/PROGRESS",t=f+".tmp";FILE*g=fopen(t.c_str(),"w");fprintf(g,"%s\n",s);fclose(g);rename(t.c_str(),f.c_str()); usleep(20000); f=string(ck)+"/COMMIT";t=f+".tmp";g=fopen(t.c_str(),"w");fprintf(g,"%lld\n",(long long)phase);fclose(g);rename(t.c_str(),f.c_str());} };
 bool fresh=true;
 while(phase<target&&stop.empty()){
  if(!m0){ rebalance(); 
    if((rep++&(B.size()<4000?255:0))==0||term){ double t=now(); if(ck&&(t-ts>every||term)){save(cf.c_str());ts=now();progress("(saved)");if(term){return 5;}} else if(t-tp>60){tp=t;progress("");} }
    double o0=nowt(); openTile(); if(m0){ size_t old=0; (void)old; kpv.resize(m0+1); // checksums start only for blocks that have none yet
      for(size_t i=kpn;i<m0;i++)kpv[i]=modP(B[i].k); kpn=m0; TT[4]+=nowt()-o0; } }
  if(m0){ if(!tilePhase()){ closeTile(); i64 d=0; nFull++; double tq=nowt(); int ev=slowPhase(0,St{'D',0},d); T2+=nowt()-tq; if(ev==-2)break; phase++; continue; } if(stop.size())break; phase++; 
    // the boundary may need work while the tile is open: only the blocks far behind it change
    if(m0)rebalance(); if(m0&&B.size()<m0+T+4)closeTile(); }
  else { i64 d=0; nSingle++; double tq=nowt(); int ev=slowPhase(0,St{'D',0},d); T2+=nowt()-tq; if(ev==-2)break; phase++; }
 }
 if(stop.size()){ if(m0&&tt){string s=stop;closeTile();} printf("STOP %s at phase %lld (phases completed); tail %s\n",stop.c_str(),(long long)phase,wstr(tail_).c_str()); if(ck){save((string(ck)+"/final").c_str());FILE*g=fopen((string(ck)+"/RESULT").c_str(),"w");fprintf(g,"%s after %lld phases; tail %s\n",stop.c_str(),(long long)phase,wstr(tail_).c_str());fclose(g);} progress("(stopped)"); }
 else { if(m0)closeTile(); rebalance(); if(ck)save(cf.c_str()); if(dmp)dump();else progress("(target)"); }
 fprintf(stderr,"approx+carries %.2f slow %.2f (tail %.2f) small data %.2f open %.2f\n",TT[0],TT[1],TT[3],TT[2],TT[4]); fprintf(stderr,"tiles %lld full %lld single %lld | tile s %.1f single s %.1f total %.1f\n",(long long)nTiles,(long long)nFull,(long long)nSingle,T1,T2,now()-t0); return 0; }
