// Halting rate of the token machine of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE from random law-abiding starts
// (NBLOCKS closed blocks of length 2 mod 4, D before blank tape; step functions of c/hunt.c).
// build: gcc -O2 -o ensemble ensemble.c -lm     usage: ./ensemble SEED0 SECONDS TMAX NBLOCKS   (e.g. 1000000 1650 1e10 4)
// prints  H seed T_danger k z2 T_end result (1 = halt)  per start that reaches Danger,  N starts,  and per decade d of steps
// D d starts_at_risk stops_at_a_defect pairs triples scar_births
#include <time.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CAP 100000
typedef struct { int isD; int nL; long L[CAP]; long c; long g; /* -1 = none */ int nR; long Rk[CAP]; long Rz[CAP]; /* R stored far..near: top = nR-1; Rz -1 = none */ } Cfg;
static long pop(Cfg*x){ return x->nL? x->L[--x->nL] : 0; }
static void pushL(Cfg*x,long b){ x->L[x->nL++]=b; }
static void pushR(Cfg*x,long k,long z){ x->Rk[x->nR]=k; x->Rz[x->nR]=z; x->nR++; }
static long long T=3; /* TM steps */
static void push_chain(Cfg*x,long k,long g){
  if(g<0){ x->nR=0; pushR(x,k,-1); return; }
  long z=g-1;
  if(z==1){ x->Rk[x->nR-1]+=k; return; }
  pushR(x,k,z);
}
// returns 0 ok, 1 halt (z odd small), 2 odd/111
static int step(Cfg*x){
  if(x->isD){
    if(x->c&1){ T+=x->c+5; long k=(x->c+1)/2; push_chain(x,k,x->g); x->isD=0; x->c=1; x->g=0; return 0; }
    long b2=pop(x), b3=pop(x); T+=x->c+9+b2; push_chain(x,x->c/2,x->g); x->c=b3+3; x->g=b2+1; return 0;
  }
  int t=x->nR-1; long k=x->Rk[t], z=x->Rz[t];
  if(z<0){ T+=2*k+2; pushL(x,x->c+1); x->isD=1; x->c=2*k; x->g=-1; x->nR=0; return 0; }
  if(z==2){ T+=2*k+1; pushL(x,x->c+1); x->c=2*k-1; x->nR--; return 0; }
  if(z==1||z==3) return 1;
  if(z>=4){ T+=2*k+2; pushL(x,x->c+1); x->isD=1; x->c=2*k; x->g=z-3; x->nR--; return 0; }
  // defect
  long k2=x->Rk[t-1], z2=x->Rz[t-1];
  if(k==1){ long b2=pop(x), b3=pop(x); T+=x->c+9+b2; x->nR--; x->Rk[t-1]=k2+(x->c-1)/2; x->isD=1; x->c=b3+3; x->g=b2+1; return 0; }
  T+=4*k; if(k2>=2){ x->nR--; x->Rk[t-1]=k2-1; x->isD=1; x->c+=4; x->g=2*k-3; return 0; }
  if(z2<0){ x->nR=0; x->isD=1; x->c+=4; x->g=-1; return 0; }
  if(z2==0) return 2;
  x->nR-=2; x->isD=1; x->c+=4; x->g=2*k-4+z2; return 0;
}
static Cfg A; static long long n=0;
/* The common stops with the configuration in local variables, until n >= nstop, T >= tstop or a stop that needs step()
   (a defect, a lone 1, the right end, the halt); the caller makes that one step. Same stops, n and T as step(). */
static void fast(long long nstop,long long tstop){
  long*restrict L=A.L; long*restrict Rk=A.Rk; long*restrict Rz=A.Rz; int nL=A.nL,nR=A.nR,isD=A.isD; long c=A.c,g=A.g; long long n0=n,t0=T;
  while(n0<nstop&&t0<tstop){
    if(isD){
      if(g<3) break;                       /* blank, or a merge or a defect is made: leave to step() */
      if(c&1){
        if(g>=5&&c>1){ t0+=2*c+8; n0+=2; L[nL++]=2; c+=1; g-=4; continue; } /* push ((c+1)/2,g-1), S with c=1, visit it */
        if(g==3&&c>1){ t0+=2*c+7; n0+=2; L[nL++]=2; g=0; isD=0; continue; } /* the same with a gap of 2 left: S, c -> c */
        break; }
      long b2=nL?L[--nL]:0,b3=nL?L[--nL]:0; t0+=c+9+b2; n0++; Rk[nR]=c/2; Rz[nR]=g-1; nR++; c=b3+3; g=b2+1; continue;
    }
    long k=Rk[nR-1],z=Rz[nR-1]; if(k==1||z<2||z==3) break;
    L[nL++]=c+1; nR--; n0++;
    if(z==2){ t0+=2*k+1; c=2*k-1; } else { t0+=2*k+2; isD=1; c=2*k; g=z-3; }
  }
  A.nL=nL; A.nR=nR; A.isD=isD; A.c=c; A.g=g; n=n0; T=t0;
}

#include <math.h>
static unsigned long long rs; static unsigned long long rnd(void){ rs+=0x9E3779B97F4A7C15ULL; unsigned long long z=rs; z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL; z=(z^(z>>27))*0x94D049BB133111EBULL; return z^(z>>31); }
static long geo(void){ long m=0; while(m<12&&rnd()%100<45) m++; return m; } /* P(2)=.55, like the run's blocks */

static long ND[20][5]; /* per decade: starts at risk, stops at a defect, pairs, triples, births */
int main(int argc,char**argv){ long s0=atol(argv[1]); double secs=atof(argv[2]); long long tmax=(long long)atof(argv[3]); int nb=atoi(argv[4]); time_t t0=time(0); long s;
  for(s=s0;time(0)-t0<secs;s++){ rs=s*1000003ULL+7; A.isD=1; A.nR=0; A.nL=0; A.g=-1; for(int i=0;i<nb;i++) A.L[A.nL++]=4*geo()+2; A.c=2*(2*geo()+1); n=0; T=0;
    long long td=0; int kd=0; long zd=0; int res=0;
    while(T<tmax){ fast(1LL<<62,tmax); if(T>=tmax) break;
      if(!A.isD&&A.nR>=2){ int t=A.nR-1; if(A.Rz[t]==0){ int d=T>0?(int)log10((double)T):0; long k=A.Rk[t],k2=A.Rk[t-1],z2=A.Rz[t-1]; ND[d][1]++; if(k%2==0) ND[d][2]++; if(k%2==0&&A.c%4==3) ND[d][3]++; if(k2==2&&z2>=0&&k>=2) ND[d][4]++;
          if(!td&&k>=2&&k2==1&&z2>=0){ td=T; kd=k; zd=z2; } } }
      int r=step(&A); if(r){ res=r; break; } n++; if(td&&T>td+1000000000LL&&T>10*td) break; }
    int e=(int)log10((double)(T>0?T:1)); for(int d=0;d<=e&&d<20;d++) ND[d][0]++;
    if(td||res) printf("H %ld %lld %d %ld %lld %d\n",s,td,kd,zd,T,res); }
  printf("N %ld\n",s-s0); for(int d=2;d<20;d++) if(ND[d][0]) printf("D %d %ld %ld %ld %ld %ld\n",d,ND[d][0],ND[d][1],ND[d][2],ND[d][3],ND[d][4]); return 0; }
