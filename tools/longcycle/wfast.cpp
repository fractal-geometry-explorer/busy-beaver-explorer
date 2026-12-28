// wfast: the word W of 1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD left of an endless run of ones, very many visits, with a search
// for a repeat.  usage: wfast SECONDS [MAXVISITS] [REF]   (REF=1: plain simulation, prints the same lines, for checking)
// W is a stack of cells (bits).  L1: the top 32 cells -> what they become until the head leaves them to the left or they
// get too short or long.  L2: (cells above, state, next 32 cells) -> what happens until the visit ends or the head leaves
// again.  Both tables keep the whole key.  The repeat test: a saved W (Brent); when all cells read since are there again
// on top, the visits since can be repeated.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <ctime>
#ifndef PLUS
#define PLUS 0
#endif
#ifndef CH
#define CH 16
#endif
typedef uint64_t u64; typedef unsigned __int128 u128;
static const int Wt[6][2]={{1,1},{0,0},{1,1},{1,1},{-1,0},{1,0}},Dt[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{0,1},{1,1}},St[6][2]={{1,0},{2,5},{3,2},{4,1},{-1,0},{5,3}};
static u64*B; static long len=0; static const long CAPB=1L<<38;
static inline u64 get(long p,int n){ long i=p>>6;int s=p&63; u64 x=B[i]>>s; if(s)x|=B[i+1]<<(64-s); return n==64?x:x&((1ULL<<n)-1); }
static inline void put(long p,int n,u64 v){ if(!n)return; long i=p>>6;int s=p&63; u64 m=n==64?~0ULL:(1ULL<<n)-1; v&=m; B[i]=(B[i]&~(m<<s))|(v<<s); if(s&&s+n>64){int r=64-s; B[i+1]=(B[i+1]&~(m>>r))|(v>>r);} }
struct res{ u128 v; int16_t L; int8_t q; uint32_t vis; };  // q<0: at the start of a visit
struct e1{ uint32_t k; uint8_t used; res r; }; struct e2{ u128 v; uint32_t u; int16_t L; int8_t q; uint8_t used; res r; };
static e1*T1; static e2*T2; static const int B1=22,B2=23;
static unsigned char c[1<<20];
static int pack(int L,u128&v){ v=0; if(L>128)return 0; for(int i=L-1;i>=0;i--)v=v*2+c[i]; return 1; }
// simulate cells c[0..L-1], ones beyond.  many: go on over visits
static res sim(int L,int q,int h,bool many,bool&ok){ int fr=L; uint32_t vis=0; long st=0; res r; ok=true;
  for(;;){ if(h>=fr){ if(q==0){ vis++; while(fr>0&&c[fr-1])fr--; q=2; if(!many||fr==0||fr>60||st>4000){r.q=-1;r.L=fr;r.vis=vis;ok=pack(fr,r.v);return r;} h=fr-1; continue; } c[fr++]=1; }
    if(h<0){ r.q=q;r.L=fr;r.vis=vis;ok=pack(fr,r.v);return r; }
    int x=c[h]; if(Wt[q][x]<0){printf("HALT rule reached\n");exit(3);} c[h]=Wt[q][x]; h+=Dt[q][x]; q=St[q][x]; st++; } }
static u64 V=0; static long low; static u64 miss1,miss2,raw,look;
static void plainvisit(){ long base=len-4096; if(base<0){base=0;} int L=len-base; for(int i=0;i<L;i++)c[i]=(B[(base+i)>>6]>>((base+i)&63))&1; bool ok; int fr=L,q=2,h=L-1,mn=h;
  for(;;){ if(h>=fr){ if(q==0){ while(fr>0&&c[fr-1])fr--; break;} c[fr++]=1; } if(h<0){printf("too deep\n");exit(4);} if(h<mn)mn=h; int x=c[h]; if(Wt[q][x]<0){printf("HALT rule reached\n");exit(3);} c[h]=Wt[q][x];h+=Dt[q][x];q=St[q][x]; }
  (void)ok; if(fr<mn)mn=fr; for(int i=mn;i<fr;i+=64){ u64 v=0; int n=fr-i<64?fr-i:64; for(int j=n-1;j>=0;j--)v=v*2+c[i+j]; put(base+i,n,v);} len=base+fr; if(base+mn<low)low=base+mn; V++; raw++; }
static inline u64 mix(u64 x){ x^=x>>31; x*=0x9E3779B97F4A7C15ULL; x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; return x^(x>>32); }
static inline void putv(long p,const res&r){ if(r.L<=64)put(p,r.L,(u64)r.v); else { put(p,64,(u64)r.v); put(p+64,r.L-64,(u64)(r.v>>64)); } }
static unsigned char cc[1<<17];
static void deep(long b,const res&r){ const int off=1<<16; int got=off; auto fetch=[&](){ got-=64; u64 x=get(b-(off-got),64); for(int i=0;i<64;i++)cc[got+i]=x>>i&1; };
  for(int i=0;i<r.L;i++)cc[off+i]=(int)(r.v>>i)&1; int fr=off+r.L,q=r.q,hh=off-1,mn=off;
  for(;;){ if(hh>=fr){ if(q==0){ for(;;){ if(fr-1<got)fetch(); if(!cc[fr-1])break; fr--; } break; } cc[fr++]=1; } if(hh<got){ if(got<128||b-(off-got)<64){printf("too deep\n");exit(4);} fetch(); } if(hh<mn)mn=hh; int x=cc[hh]; if(Wt[q][x]<0){printf("HALT rule reached\n");exit(3);} cc[hh]=Wt[q][x];hh+=Dt[q][x];q=St[q][x]; }
  if(fr<mn)mn=fr; for(int i=mn;i<fr;i+=64){ u64 v=0;int n=fr-i<64?fr-i:64; for(int j=n-1;j>=0;j--)v=v*2+cc[i+j]; put(b+(i-off),n,v);} len=b+(fr-off); if(b+(mn-off)<low)low=b+(mn-off); raw++; }
static void adv(){ uint32_t u=get(len-CH,CH); u64 h=mix(u)>>(64-B1); e1&e=T1[h]; look++;
  if(!e.used||e.k!=u){ miss1++; for(int i=0;i<CH;i++)c[i]=u>>i&1; bool ok; res r=sim(CH,2,CH-1,true,ok); if(!ok){plainvisit();return;} e.k=u;e.used=1;e.r=r; }
  res r=e.r; long b=len-CH; u64 vis=r.vis;
  while(r.q>=0){ if(r.L+CH>126||b<64){ // write nothing of the running visit: redo it plainly needs the visit start, so do it raw from here
      deep(b,r); V+=vis+1; return; }
    b-=CH; uint32_t w=get(b,CH); u64 k=mix((u64)r.v^mix((u64)(r.v>>64)+w*0x100000001B3ULL+r.L*977+r.q)); e2&f=T2[k>>(64-B2)]; look++;
    if(!f.used||f.u!=w||f.L!=r.L||f.q!=r.q||f.v!=r.v){ miss2++; for(int i=0;i<CH;i++)c[i]=w>>i&1; for(int i=0;i<r.L;i++)c[CH+i]=(int)(r.v>>i)&1; bool ok; res s=sim(CH+r.L,r.q,CH-1,false,ok);
      if(!ok){ b+=CH; r.L=(int16_t)r.L; // too long for the table
        deep(b,r); V+=vis+1; return; }
      f.v=r.v;f.u=w;f.L=r.L;f.q=r.q;f.used=1;f.r=s; }
    r=f.r; vis+=r.vis; }
  putv(b,r); len=b+r.L; if(b<low)low=b; V+=vis; // cells of r that joined the run: also those below b
  while(len>0&&(B[(len-1)>>6]>>((len-1)&63)&1)){len--; if(len<low)low=len;} }
int main(int a,char**v){ double secs=atof(v[1]); u64 maxv=a>2?strtoull(v[2],0,10):~0ULL; bool ref=a>3; B=(u64*)calloc(CAPB>>9,8+0); 
  T1=(e1*)calloc(1L<<B1,sizeof(e1)); T2=(e2*)calloc(1L<<B2,sizeof(e2)); time_t t0=time(0);
  // blank left end: 4096 zero cells first
  len=4096+1; put(4096,1,0); low=len; 
  while(V<3000)plainvisit();
  static u64 S[4096]; long sl=0; u64 sv=0,next=1<<20; u64 it=0; static long rm=0;
  while(V<maxv){ if(ref)plainvisit(); else adv();
    if((++it&0xFFFFF)==0){ if(difftime(time(0),t0)>secs)break; if(len>(CAPB>>3)-10000)break; }
    if(sv&&len>=sl&&get(len-64,64)==S[0]){ long need=sl-low, g=0; while(g*64<need&&g<4096&&get(len-64*(g+1),64)==S[g])g++; if(g*64>=need){ printf("REPEAT: visits %llu to %llu, period %llu, W %ld -> %ld, read %ld cells\n",(unsigned long long)sv,(unsigned long long)V,(unsigned long long)(V-sv),sl,len,need); return 0; } if(g>rm)rm=g; }
    if(V>=next){ printf("visit %llu W %ld read %ld of saved, longest agreement %ld words, %.0f s, lookups %llu miss %llu %llu raw %llu\n",(unsigned long long)V,len-4097,sl-low,rm,difftime(time(0),t0),(unsigned long long)look,(unsigned long long)miss1,(unsigned long long)miss2,(unsigned long long)raw); fflush(stdout);
      for(long g=0;g<4096&&len>64*(g+1);g++)S[g]=get(len-64*(g+1),64); sl=len;low=len;sv=V;next=V+V/2;rm=0; } }
  u64 h=0; for(long p=0;p+64<=len;p+=64)h=mix(h^get(p,64)); printf("END visit %llu W %ld hash %llx\n",(unsigned long long)V,len-4097,(unsigned long long)h); }
