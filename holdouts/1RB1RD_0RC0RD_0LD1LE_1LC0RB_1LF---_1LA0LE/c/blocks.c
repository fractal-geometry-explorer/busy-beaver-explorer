/* The run of 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE by the block rules (README, "Block rules").
   usage: blocks PASSES [x y]     follow the run from blank tape (or from the event (10)^x 0^y) for PASSES passes
          blocks odds PASSES N SEED X   N random starts with x in X..2X, y even below 2X, PASSES passes each
          blocks check N X1 Z1 ... x y   print N events from the tape (10)^X1 0^Z1 ... (10)^x 0^y, for comparison with events.c
   gcc -O2 -o blocks blocks.c.  A buffer printed as -1 is one that was overrun by one 0: the next sweep that meets it halts. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef int64_t ll;
#define MAXS 4096
#define MAXR 64
static ll SX[MAXS],SZ[MAXS]; static int ns;      /* buffers: (10)^SX 0^SZ, the last one next to the copy */
static ll R[MAXR]; static int nr; static ll a,z; /* front: (10)^a 0^z D> then blocks R[0], ones R[1], blocks R[2], ... */
static ll x,y; static ll pushes,walls[4],maxdepth; static int verbose;
enum {OK,HALT,ODD,RIGHT,LEFT};
static void norm(void){ int i=2;
  while(i<nr){ if(R[i]==0){ if(i+1<nr){R[i-1]+=R[i+1]; memmove(R+i,R+i+2,(nr-i-2)*sizeof(ll)); nr-=2;} else nr--; } else i+=2; }
  if(nr%2==1&&R[nr-1]>=1){ R[nr-1]--; if(nr>1&&R[nr-1]==0){R[nr-2]++; nr--;} else R[nr++]=1; } }
static void ins2(ll p,ll q){ memmove(R+2,R,nr*sizeof(ll)); nr+=2; R[0]=p; R[1]=q; }
/* the sweep left reaches a run of m pairs; R = [m-1, ones, ...] is already set */
static int left(ll m){
  for(;;){ if(ns==0){a=1;z=0;R[0]=m-1;norm();return OK;}
    ll Z=SZ[ns-1],X=SX[ns-1];
    if(Z==-1){ walls[2]++; return HALT; }
    if(Z==3){ ns--; a=X+1;z=0;R[0]=m-1;norm();walls[0]++; if(verbose)printf("  buffer used up: joined to %lld pairs\n",(long long)X); return OK; }
    if(Z==1){ ns--; walls[1]++; if(verbose)printf("  buffer at 1: the front takes %lld pairs again\n",(long long)X);
      if(m==1){ if(R[1]!=2||nr<3) return ODD; R[1]=1; R[2]-=1; R[0]=2; ins2(X-1,2); m=X; norm(); continue; }
      R[0]=m-2; ins2(1,1); ins2(X-1,2); m=X; norm(); continue; }
    SZ[ns-1]=Z-3; /* 2 becomes -1: one 0 too many was eaten */ a=1;z=0;R[0]=m-1;norm(); return OK; } }
static int one(void){ if(ns){ if(SZ[ns-1]==-1){ if(nr<3||R[2]<1) return ODD; R[2]--; norm(); a=SX[--ns]+1; z=0; return OK; } if(SZ[ns-1]==1){a=SX[--ns]+1;z=0;return OK;} SZ[ns-1]--; } a=1;z=0; return OK; }
/* one whole pass, by the block rules, from the event (x,y) to the next event */
static int pass(void){
  R[0]=x-1;R[1]=2;R[2]=y/2;R[3]=1;nr=4; int r=left(x); if(r) return r;
  for(int it=0;;it++){ if(nr>MAXR-8) return ODD;
    if(it>100000) return ODD;
    if(nr==2&&R[0]==3&&R[1]==1&&z==0&&a>=2) return RIGHT;          /* runs right for ever */
    if(a==1&&z==0&&nr>4&&R[0]==0&&R[1]==1&&R[2]==1){                /* eats the buffer one 0 at a time */
      if(ns==0) return LEFT;
      ll q=SZ[ns-1]; if(q>1){ R[3]+=q-1; SZ[ns-1]=1; } }
    ll b=R[0];
    if(b>=2){ ll k=b/2; a+=k; z+=2*k; R[0]=b-2*k; continue; }
    if(b==0){
      if(nr==1){ if(a>=2){a--; R[0]=z/2+1;R[1]=1;nr=2;z=0;norm();continue;} if(z){R[0]=0;R[1]=1;R[2]=z/2;R[3]=1;nr=4;}else{R[0]=0;R[1]=2;nr=2;} norm(); if(one()) return ODD; continue; }
      if(R[1]>=2){ ll t=R[1]/2*2; z+=t; R[1]-=t; if(R[1]==0){ if(nr>2){memmove(R,R+2,(nr-2)*sizeof(ll));nr-=2;}else{nr=1;R[0]=0;} } continue; }
      if(nr==2){ x=a; y=z+2; return OK; }
      R[2]--; if(a>=2){ a--; R[0]=z/2+2; z=0; norm(); continue; }
      R[0]=z/2+1; ins2(0,1); norm(); if(one()) return ODD; continue; }
    if(nr==2&&R[1]==1){ a++; z+=2; nr=1; R[0]=0; continue; }
    if(R[1]==2&&nr>2){ R[2]--; R[0]=z/2+2; z=0; norm(); continue; }
    if(ns==MAXS) return ODD;
    SX[ns]=a; SZ[ns]=z-1; ns++; pushes++; if(ns>maxdepth)maxdepth=ns; a=1; z=0; R[0]=0; R[1]++; } }
/* fast path: a pass with a deep buffer and no restart; returns 0 if it does not apply */
static inline int fast(void){
  ll A=2,Z=1,b=x-5,c=y/2+1; if(b<2) return 0; if(ns&&SZ[ns-1]<4) return 0;
  while(b&1){ A+=(b-1)/2+1; Z+=b-1; b=(Z+3)/2; Z=-1; c--; }
  A+=b/2+1; Z+=b+4; b=c-2; if(b<0){ if(b<-2) return 0; A--; Z-=2; b+=2; }
  while(!(b&1)){ A+=b/2; Z+=b; b=(Z+3)/2; Z=-1; if(b==2) return 0; }
  A+=(b-1)/2; Z+=b-1; x=A+1; y=Z+5; if(ns) SZ[ns-1]-=3; return 1; }
static uint64_t s0; static uint64_t rn(void){ s0+=0x9E3779B97F4A7C15ull; uint64_t q=s0; q=(q^(q>>30))*0xBF58476D1CE4E5B9ull; q=(q^(q>>27))*0x94D049BB133111EBull; return q^(q>>31); }
int main(int c,char**v){
  if(c>2&&!strcmp(v[1],"check")){ /* print the events, for comparison with the machine */
    ll n=atoll(v[2]); int i=3; ns=0; for(;i+3<c;i+=2){SX[ns]=atoll(v[i]);SZ[ns++]=atoll(v[i+1]);} x=atoll(v[i]);y=atoll(v[i+1]); int nof=getenv("NOFAST")!=0;
    while(n--){ if(nof||!fast()){int r=pass(); if(r){printf(r==HALT?"HALT\n":r==RIGHT?"RIGHT\n":r==LEFT?"LEFT\n":"ODD\n");return 0;}} for(int k=0;k<ns;k++)printf("%lld %lld ",(long long)SX[k],(long long)SZ[k]); printf("%lld %lld\n",(long long)x,(long long)y);} return 0; }
  if(c>5&&!strcmp(v[1],"odds")){ ll P=atoll(v[2]),N=atoll(v[3]),X=atoll(v[5]); s0=atoll(v[4]); ll h=0,o=0,lp=0; ll dec[20]={0};
    for(ll i=0;i<N;i++){ ns=0; x=X+rn()%X; y=2*(rn()%X); ll p=0; int r=0; for(;p<P;p++) if(!fast()&&(r=pass())) break;
      if(r==HALT){h++; int d=0; ll q=p+1; while(q>=10){q/=10;d++;} dec[d]++;} else if(r==ODD)o++; else if(r)lp++; }
    printf("starts %lld halted %lld odd %lld for-ever %lld pushes %lld joined %lld wall-again %lld depth %lld; halts by decade of passes:",(long long)N,(long long)h,(long long)o,(long long)lp,(long long)pushes,(long long)walls[0],(long long)walls[1],(long long)maxdepth); for(int d=0;d<14;d++)printf(" %lld",(long long)dec[d]); printf("\n"); return 0; }
  ll P=atoll(v[1]); ll p=0; if(c>3){x=atoll(v[2]);y=atoll(v[3]);} else {x=1;y=4;p=1;} verbose=1; int r=0;
  for(;p<P;p++){ if(fast()) continue; ll q=pushes,X=x,Y=y; int d=ns; if((r=pass())) break;
    if((pushes!=q&&p>1000)||(d&&ns<d&&p>1000)){ printf("pass %lld from (%lld,%lld):",(long long)p,(long long)X,(long long)Y); for(int k=0;k<ns&&k<6;k++)printf(" [%lld pairs, buffer %lld = %d mod 3]",(long long)SX[k],(long long)SZ[k],(int)(SZ[k]%3)); printf(" then (%lld,%lld)\n",(long long)x,(long long)y); fflush(stdout);} }
  printf("%s after %lld passes at (%lld,%lld), %d buffers\n",r==HALT?"HALT":r==ODD?"ODD CASE":r==RIGHT?"RUNS RIGHT FOR EVER":r==LEFT?"RUNS LEFT FOR EVER":"no halt",(long long)p,(long long)x,(long long)y,ns); }
