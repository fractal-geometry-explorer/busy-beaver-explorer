// How often do random residues halt?  Two stages, for 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA.
//
// Stage 1 follows phases with random z mod 4 and records every stack in which one of the nearest 60 runs becomes odd
// (an entry).  All halts found so far came out of such a stack.  Stage 2 continues from the entries with fresh random
// residues until no odd run is left there, and counts halts.  Rate per phase = entries / phases * halts / continuations;
// a halt from a stack with only even runs would show in stage 1.
//
// g++ -O3 -march=native -o rate rate.cpp -lgmp && ./rate SEED SECONDS1 SECONDS2
#include <bits/stdc++.h>
#include <gmp.h>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 u128; typedef uint32_t u32;
static const int Wr[6][2]={{1,1},{1,0},{1,0},{1,0},{-1,1},{1,0}}, Mv[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{0,-1},{-1,-1}}, Qn[6][2]={{1,0},{2,1},{3,1},{0,4},{-1,5},{1,0}};
static vector<u32> S; static size_t n; static u64 phases=0, gen=0, cells=0; static size_t lowest;
static map<u64,u64> bon;
[[noreturn]] static void stop(const char*why,bool,const vector<u32>&){ throw why; }
// one phase, cell by cell; returns the bonus
static u32 generic(bool r3){
  gen++; vector<u32> popped; string P; // P: cells, back() nearest
  size_t n0=n; vector<u32> top(S.begin()+(n>60?n-60:0),S.begin()+n);
  auto fill=[&](){ // P empty: take the next run
    if(!n)return false; n--; P.assign(S[n],n%2==0?'1':'0'); return true; };
  auto pop=[&]()->char{ if(P.empty()&&!fill())return '0'; char c=P.back(); P.pop_back(); return c; };
  auto die=[&](const char*w){ vector<u32> t; size_t k=min<size_t>(60,n0); t.assign(top.end()-k,top.end()); n=n0-k; for(size_t i=0;i<k;i++)S[n+i]=t[i]; n=n0; stop(w,r3,{}); };
  string u=r3?"0110":"011011"; char a=pop(); u.push_back(a); int q=r3?1:3; u64 c=19;
  for(;;){
    if(u.empty()){
      if(q==1){ for(;;){ if(P.empty()&&!fill())break; if(P.back()!='0')break; P.pop_back(); c++; } break; }
      if(q!=0)die("STRANGE");
      u64 e=0; for(;;){ if(P.empty()&&!fill())break; if(P.back()!='1')break; P.pop_back(); e++; }
      u64 t=c+e; if(t<6)die("SHORT"); if(t%2)P.push_back('1'); c=2*(t/2)-1; u="011"; q=5; continue; }
    int s=u.back()-'0'; u.pop_back(); if(Wr[q][s]<0)die("HALT"); char w='0'+Wr[q][s]; cells++;
    if(Mv[q][s]>0)P.push_back(w); else { u.push_back(w); u.push_back(pop()); }
    q=Qn[q][s]; }
  // put P back as runs, joining the run below
  lowest=min(lowest,n);
  size_t i=0; while(i<P.size()){ size_t e=i; while(e<P.size()&&P[e]==P[i])e++; bool one=P[i]=='1';
    if(n==0&&!one){ i=e; continue; }
    if(n&&((n-1)%2==0)==one)S[n-1]+=e-i; else S[n++]=e-i; i=e; }
  if(n==0)die("EMPTY");
  return c-19; }
static inline u32 letter(bool r3){
  if(n+8>S.size())S.resize(S.size()*3/2+64);
  u32 c=0;
  if(n>=3&&S[n-2]>=4&&S[n-1]%2==0&&S[n-1]>=4){ u32 m=S[n-2],k=S[n-1];
    if(r3){ if(m>4){S[n-2]=m-4;S[n-1]=k+8;} else {S[n-3]+=k+8;n-=2;} phases++; return 0; }
    { if(m>4){S[n-2]=m-4;S[n-1]=6;S[n]=k-2;S[n+1]=6;n+=2;} else {S[n-3]+=6;S[n-2]=k-2;S[n-1]=6;} phases++; return 0; } }
  c=generic(r3); phases++; if(c)bon[c]++; return c; }
static const u64 P32=1853020188851841ull;
static inline u64 leap32(u64 y){ for(int i=0;i<32;i++){ if(!(y&1)){printf("EVEN z at phase %llu\n",(unsigned long long)phases);exit(4);} bool r3=(y&3)==3; y=(3*y+(r3?5:-1))/2+letter(r3); } return y; }
static inline u128 half64(u128 y){ u64 h=(u64)(y>>33); return leap32((u64)y&((1ull<<33)-1))+(u128)h*2*P32; }
// y < 2^65 or so on entry
static u128 leap64(u128 y){ return half64(half64(y)); }
static vector<mpz_t*> pw; // pw[d] = 3^(2^d)
static mpz_t& power(int d){ while((int)pw.size()<=d)pw.push_back(nullptr); if(!pw[d]){ auto p=(mpz_t*)malloc(sizeof(mpz_t)); mpz_init(*p); if(d<=6)mpz_ui_pow_ui(*p,3,1ul<<d); else mpz_mul(*p,power(d-1),power(d-1)); pw[d]=p; } return *pw[d]; }
static double t0; static double now(){ timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+t.tv_nsec*1e-9; }
static double tmul=0;
static void leap(int d,mpz_t z);
static void half(int d,mpz_t z){ // 2^d phases, any z
  u64 bits=(1ull<<d)+1; if(mpz_sizeinbase(z,2)<=bits){ leap(d,z); return; }
  mpz_t h; mpz_init(h); mpz_tdiv_q_2exp(h,z,bits); mpz_tdiv_r_2exp(z,z,bits); if(d>24)mpz_realloc2(z,bits+64);
  leap(d,z); double a=now(); mpz_mul(h,h,power(d)); mpz_mul_2exp(h,h,1); mpz_add(z,z,h); mpz_clear(h); if(d>12)tmul+=now()-a; }
static void leap(int d,mpz_t z){ // z has about 2^d+1 bits at most
  if(d==6){ u128 y=(u128)mpz_getlimbn(z,0)|((u128)mpz_getlimbn(z,1)<<64); y=leap64(y); mp_limb_t l[2]={(u64)y,(u64)(y>>64)}; mp_limb_t*w=mpz_limbs_write(z,2); w[0]=l[0];w[1]=l[1]; mpz_limbs_finish(z,2); return; }
  half(d-1,z); half(d-1,z); }

static bool oddtop(size_t w){ size_t a=n>w?n-w:0; for(size_t i=a;i<n;i++)if(S[i]&1)return true; return false; }
int main(int c,char**v){ mt19937_64 g(atoll(v[1])); double T1=atof(v[2]),T2=atof(v[3]); S.assign(1<<20,0); t0=now(); S[0]=14;n=1; vector<vector<u32>> E; u64 w=0;int nb=0; auto bit=[&]{ if(!nb){w=g();nb=64;} bool b=w&1;w>>=1;nb--; return b; };
 bool in=false; u64 g0=gen; try{ while(1){ letter(bit()); if(gen!=g0||in){ g0=gen; bool o=oddtop(60); if(o&&!in){ size_t k=min<size_t>(n,200); if((n-k)&1)k--; E.emplace_back(S.begin()+(n-k),S.begin()+n); } in=o; } if(!(phases&0xfffff)){ if(now()-t0>T1)break; } if(n>1<<19){ size_t k=n-100001; k&=~1ull; memmove(&S[0],&S[k],(n-k)*4); n-=k; } } }catch(const char*x){ printf("first stage: %s at %llu\n",x,(unsigned long long)phases); }
 u64 R=phases; map<string,u64> res; map<size_t,u64> which; u64 ep=0; double t1=now(); vector<u32> h; string ex;
 while(now()-t1<T2&&E.size()){ size_t i=ep%E.size(); auto&x=E[i]; copy(x.begin(),x.end(),S.begin()); n=x.size(); ep++; vector<u32> b; try{ while(oddtop(60)){ size_t k=min<size_t>(n,8); b.assign(S.begin()+(n-k),S.begin()+n); letter(bit()); } }catch(const char*y){ res[y]++; if(string(y)=="HALT"){which[i]++; string q; for(auto z:b)q+=to_string(z)+" "; if(ex.size()<300)ex+="["+q+"]";} } }
 printf("%llu phases, %zu entries, %llu continuations:",(unsigned long long)R,E.size(),(unsigned long long)ep); for(auto&e:res)printf(" %s %llu",e.first.c_str(),(unsigned long long)e.second); printf("; from %zu entries; rate %.3g per phase %s\n",which.size(),(double)res["HALT"]/ep*E.size()/R,ex.c_str()); }
