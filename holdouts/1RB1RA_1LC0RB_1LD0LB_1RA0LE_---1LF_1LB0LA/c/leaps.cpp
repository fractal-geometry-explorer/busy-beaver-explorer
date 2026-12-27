// Exact phases of 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA from blank tape, by leaps over 2^d phases.
//
// State: the zero block z (an exact GMP number) and the stack as runs, the last one (always 1s) nearest to the zero
// block.  A phase needs z mod 4 and the stack, and 2^(n+1) h more 0s give 2 * 3^n h more after n phases
// (lean/Leap.lean), so half(d) cuts off all but the low 2^d + 1 bits, makes 2^d phases on them and adds the product
// back.  Large products run on other threads while the low bits are followed; each is checked modulo 2^64 - 59.
// As a check of the whole run, z modulo 2^61 - 1 is also followed phase by phase from the residues that were used.
//
// letter(): the two usual phase ends as rules on runs (top3, top1 in lean/Leap.lean; the last block of 1s must be
// even and at least 4); every other phase end is run cell by cell (generic).  Only the nearest runs are kept (KEEP); the program
// stops if it needs a dropped one.  It also stops at a halt, at an even z and at a walk it cannot follow.
//
// g++ -std=c++20 -O3 -march=native -o leaps leaps.cpp -lgmp -lpthread
// ./leaps T C [checkpoint]    T * 2^C phases, in steps of 2^C (C >= 7); resumes from the checkpoint if there is one
// ./leaps rules               compares the two rules with the cell-by-cell walk on many stacks
#include <bits/stdc++.h>
#include <gmp.h>
#include <thread>
#include <future>
#include <mutex>
#include <condition_variable>
using namespace std; typedef uint64_t u64; typedef unsigned __int128 u128; typedef uint32_t u32;
static const int Wr[6][2]={{1,1},{1,0},{1,0},{1,0},{-1,1},{1,0}}, Mv[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{0,-1},{-1,-1}}, Qn[6][2]={{1,0},{2,1},{3,1},{0,4},{-1,5},{1,0}};
static vector<u32> S; static size_t n; static u64 phases=0, gen=0, cells=0; static size_t lowest; static u64 dropped=0;
static map<u64,u64> bon; static const size_t CAP=1<<26, KEEP=1<<25;
[[noreturn]] static void stop(const char*why,bool r3,const vector<u32>&tail){
  printf("%s in phase %llu (letter %d), %llu runs in the stack; stack top before the phase:",why,(unsigned long long)phases+1,r3?3:1,(unsigned long long)(dropped+n+tail.size()));
  size_t a=n>200?n-200:0; for(size_t i=a;i<n;i++)printf(" %d^%u",i%2==0,S[i]); for(size_t j=0;j<tail.size();j++)printf(" %d^%u",(n+j)%2==0,tail[j]); puts(""); fflush(stdout); exit(3); }
[[noreturn]] static void die0(const char*w){ printf("%s at phase %llu\n",w,(unsigned long long)phases); fflush(stdout); exit(5); }
// one phase, cell by cell; returns the bonus
static u32 generic(bool r3){
  gen++; vector<u32> popped; string P; // P: cells, back() nearest
  size_t n0=n; vector<u32> top(S.begin()+(n>200?n-200:0),S.begin()+n);
  auto fill=[&](){ // P empty: take the next run
    if(!n){ if(dropped)die0("NEEDS DROPPED RUNS"); return false; } n--; P.assign(S[n],n%2==0?'1':'0'); return true; };
  auto pop=[&]()->char{ if(P.empty()&&!fill())return '0'; char c=P.back(); P.pop_back(); return c; };
  auto die=[&](const char*w){ vector<u32> t; size_t k=min<size_t>(200,n0); t.assign(top.end()-k,top.end()); n=n0-k; for(size_t i=0;i<k;i++)S[n+i]=t[i]; n=n0; stop(w,r3,{}); };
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
  if(n+8>S.size()){ size_t k=(n-KEEP)&~(size_t)1; memmove(&S[0],&S[k],(n-k)*4); n-=k; dropped+=k; lowest=lowest>k?lowest-k:0; }
  u32 c=0;
  if(n>=3&&S[n-2]>=4&&S[n-1]%2==0&&S[n-1]>=4){ u32 m=S[n-2],k=S[n-1];
    if(r3){ if(m>4){S[n-2]=m-4;S[n-1]=k+8;} else {S[n-3]+=k+8;n-=2;} phases++; return 0; }
    { if(m>4){S[n-2]=m-4;S[n-1]=6;S[n]=k-2;S[n+1]=6;n+=2;} else {S[n-3]+=6;S[n-2]=k-2;S[n-1]=6;} phases++; return 0; } }
  c=generic(r3); phases++; if(c)bon[c]++; return c; }
static const u64 P32=1853020188851841ull;
// z modulo 2^61 - 1, followed phase by phase from the residues and constants used: z' = (3z + s) / 2 + c.
static const u64 M61=(1ull<<61)-1; static u64 zz=11;
static inline void track(int s,u32 c){ u128 t=(u128)zz*3+(u64)(M61+s)+2*(u64)c; u64 a=(u64)(t&M61)+(u64)(t>>61); if(a>=M61)a-=M61; zz=(a>>1)|((a&1)<<60); }
static inline u64 leap32(u64 y){ for(int i=0;i<32;i++){ if(!(y&1)){printf("EVEN z at phase %llu\n",(unsigned long long)phases);exit(4);} bool r3=(y&3)==3; u32 c=letter(r3); int s=r3?5:-1; y=(3*y+s)/2+c; track(s,c); } return y; }
static inline u128 half64(u128 y){ u64 h=(u64)(y>>33); return leap32((u64)y&((1ull<<33)-1))+(u128)h*2*P32; }
// y < 2^65 or so on entry
static u128 leap64(u128 y){ return half64(half64(y)); }

static double t0; static double now(){ timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+t.tv_nsec*1e-9; }
static const int BIG=18; // from 2^BIG phases on, products run beside the small counter
static mpz_t pw[40]; static bool have[40]; 
struct Slots{ mutex m; condition_variable c; int k=3; void acquire(){ unique_lock<mutex> l(m); c.wait(l,[&]{return k>0;}); k--; } void release(){ { lock_guard<mutex> l(m); k++; } c.notify_one(); } }; static Slots slots; // products at a time
static const u64 PR=18446744073709551557ull; // prime: every large product is checked modulo it
static u64 md(mpz_srcptr x){ return mpz_fdiv_ui(x,PR); }
static void mul(mpz_t r,mpz_srcptr a,mpz_srcptr b){ mpz_mul(r,a,b); if((u64)((u128)md(a)*md(b)%PR)!=md(r)){ puts("PRODUCT WRONG"); fflush(stdout); _exit(6); } }
static mpz_t& power(int d){ if(!have[d]){ mpz_init(pw[d]); if(d<=6)mpz_ui_pow_ui(pw[d],3,1ul<<d); else { mpz_t&q=power(d-1); mpz_mul(pw[d],q,q); } have[d]=true; } return pw[d]; }
static void leap(int d,mpz_t z);
static atomic<double> tmul;
static void half(int d,mpz_t z){ // 2^d phases, any z
  u64 bits=(1ull<<d)+1; if(mpz_sizeinbase(z,2)<=bits){ leap(d,z); return; }
  mpz_t h; mpz_init(h); mpz_tdiv_q_2exp(h,z,bits); mpz_tdiv_r_2exp(z,z,bits); mpz_t&p=power(d);
  if(d<BIG){ leap(d,z); mpz_mul(h,h,p); mpz_mul_2exp(h,h,1); mpz_add(z,z,h); mpz_clear(h); return; }
  mpz_realloc2(z,bits+64);
  size_t L=mpz_size(p), H=mpz_size(h), np=max<size_t>(1,(H+L/2)/L); vector<mpz_t> r(np); vector<future<void>> f;
  for(size_t i=0;i<np;i++){ mpz_init(r[i]); f.push_back(async(launch::async,[&,i]{ slots.acquire(); double a=now(); size_t lo=i*L, hi=i+1==np?H:(i+1)*L; mp_size_t len=hi-lo; const mp_limb_t*hp=mpz_limbs_read(h)+lo; while(len&&!hp[len-1])len--; mpz_t part; mpz_srcptr pp=mpz_roinit_n(part,hp,len); mul(r[i],pp,p); tmul+=now()-a; slots.release(); })); }
  leap(d,z); for(auto&x:f)x.get(); mpz_clear(h);
  // z += 2 * sum r[i] << (64 L i)
  mpz_t s; mpz_init(s); for(size_t i=np;i-->0;){ if(i+1<np)mpz_mul_2exp(s,s,64*L); mpz_add(s,s,r[i]); mpz_clear(r[i]); } mpz_mul_2exp(s,s,1); mpz_add(z,z,s); mpz_clear(s); }
static void leap(int d,mpz_t z){
  if(d==6){ u128 y=(u128)mpz_getlimbn(z,0)|((u128)mpz_getlimbn(z,1)<<64); y=leap64(y); mp_limb_t*w=mpz_limbs_write(z,2); w[0]=(u64)y;w[1]=(u64)(y>>64); mpz_limbs_finish(z,2); return; }
  half(d-1,z); half(d-1,z); }
static void line(mpz_t z){ bool ok=mpz_fdiv_ui(z,M61)==zz; if(!ok){ puts("Z DOES NOT MATCH ITS RESIDUES"); fflush(stdout); exit(9); } printf("phase %llu  %.1fs (products %.1fs)  z: %zu bits, mod 1000000007 = %lu, mod 2^64-59 = %llu  runs %llu (lowest %llu)  cell by cell %.2f%%  top %u %u %u\n",(unsigned long long)phases,now()-t0,(double)tmul,mpz_sizeinbase(z,2),mpz_fdiv_ui(z,1000000007),(unsigned long long)md(z),(unsigned long long)(dropped+n),(unsigned long long)(dropped+lowest),100.0*gen/phases,S[n-3],S[n-2],S[n-1]); fflush(stdout); }
static void save(const char*f,mpz_t z){ string t=string(f)+".tmp"; FILE*o=fopen(t.c_str(),"wb"); u64 k=min<size_t>(n,1<<20); if((n-k)%2)k--; u64 sz=mpz_size(z), h[7]={phases,dropped+n-k,k,sz,gen,md(z),zz}; bool ok=fwrite(h,8,7,o)==7&&fwrite(&S[n-k],4,k,o)==k&&fwrite(mpz_limbs_read(z),8,sz,o)==sz; ok&=fclose(o)==0; if(ok)rename(t.c_str(),f); else puts("save failed"); }
static bool load(const char*f,mpz_t z){ FILE*o=fopen(f,"rb"); if(!o)return false; u64 h[7]; if(fread(h,8,7,o)!=7)abort(); phases=h[0];dropped=h[1];n=h[2];gen=h[4];zz=h[6]; if(fread(&S[0],4,n,o)!=n)abort(); mp_limb_t*w=mpz_limbs_write(z,h[3]); if(fread(w,8,h[3],o)!=h[3])abort(); mpz_limbs_finish(z,h[3]); fclose(o); if(md(z)!=h[5]){puts("bad checkpoint");exit(7);} return true; }
// The rules against the cell-by-cell walk: tops 1^p 0^m 1^k with p < 40, 4 <= m < 60, even k from 4 to 58, on a fixed base.
static int rules(){ u64 cases=0,bad=0;
  for(u32 p=1;p<40;p++)for(u32 m=4;m<60;m++)for(u32 k=4;k<60;k+=2)for(int r=0;r<2;r++){ 
    const u32 b[7]={6,8,6,6,p,m,k}; copy(b,b+7,S.begin()); n=7; u64 g=gen; u32 c=letter(r); if(gen!=g)return 1; vector<u32> A(S.begin(),S.begin()+n);
    copy(b,b+7,S.begin()); n=7; u32 c2=generic(r); vector<u32> B(S.begin(),S.begin()+n); cases++; bad+=A!=B||c!=c2; }
  printf("%llu cases, %llu differences\n",(unsigned long long)cases,(unsigned long long)bad); return bad>0; }
int main(int argc,char**argv){
  if(argc==2&&string(argv[1])=="rules"){ S.assign(CAP,0); return rules(); }
  if(argc<3){ puts("usage: leaps T C [checkpoint] | leaps rules"); return 2; }
  u64 T=atoll(argv[1]); int C=atoi(argv[2]); const char*ck=argc>3?argv[3]:nullptr; t0=now(); S.assign(CAP,0); S[0]=14; n=1; lowest=0; mpz_t z; mpz_init_set_ui(z,11);
  if(ck&&load(ck,z)){ lowest=n; printf("resumed: "); line(z); if(phases%(1ull<<C))return 8; }
  else { leap(6,z); for(int d=6;d<C;d++){ lowest=n; half(d,z); if(d>=16)line(z); } }
  while(phases<(T<<C)){ lowest=n; half(C,z); line(z); if(ck&&now()-t0>60)save(ck,z); }
  printf("bonuses:"); for(auto&b:bon)printf(" %llu:%llu",(unsigned long long)b.first,(unsigned long long)b.second); puts(""); }
