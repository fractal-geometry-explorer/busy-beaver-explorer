// Token machine of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE (README "The charge life cycle") in C, and
// scar planting: at each S-at-defect event (defect (k>=2,0) followed by (k2>=3,z2 finite)) copy the configuration,
// set k2 = 2 (the defect then annihilates and leaves a scar (1,z2)), and follow the copy until the scar closes or
// Danger (S at a defect (k>=2,0) followed by (1, finite)).
// usage: gcc -O2 -o plant c/plant.c && ./plant 1.3e11 2e8 dump.txt   (about 25 minutes; README "Planted scars")
// The dump has a P line per planted configuration and a D line per Danger reached; py/plant_tapes.py turns P lines
// into tapes for c/tmfrom.c, which runs the real machine from them.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define CAP 100000
typedef struct { int isD; int nL; long L[CAP]; long c; long g; /* -1 = none */ int nR; long Rk[CAP]; long Rz[CAP]; /* R stored far..near: top = nR-1; Rz -1 = none */ } Cfg;
static long pop(Cfg*x){ return x->nL? x->L[--x->nL] : 0; }
static void pushL(Cfg*x,long b){ x->L[x->nL++]=b; }
static void pushR(Cfg*x,long k,long z){ x->Rk[x->nR]=k; x->Rz[x->nR]=z; x->nR++; }
static int haltflag; static long long T=3; /* TM steps */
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
  x->nR-=2; x->isD=1; x->c+=4; x->g=2*k-2+z2; return 0;
}
static int isdanger(Cfg*x){ if(x->isD||x->nR<2) return 0; int t=x->nR-1; return x->Rz[t]==0 && x->Rk[t]>=2 && x->Rk[t-1]==1 && x->Rz[t-1]>=0; }
static int hasscar(Cfg*x){ for(int i=0;i<x->nR;i++) if(x->Rk[i]==1&&x->Rz[i]>=0) return 1; return x->isD&&x->c==2&&x->g>=0; }
static Cfg A,B;
int main(int argc,char**argv){
  long long N=atof(argv[1]); long long F=atof(argv[2]); FILE*dump=argc>3?fopen(argv[3],"w"):NULL;
  // start: ('D', [], 3, None, []) after 3 TM steps
  A.isD=1; A.nL=0; A.c=3; A.g=-1; A.nR=0;
  long long nann=0,dann=0,ncln=0,dcln=0,nev=0,nd=0,ncl=0,nto=0, realscar=0, realdanger=0;
  for(long long n=0;n<N;n++){
    if(isdanger(&A)){ realdanger++; printf("REAL DANGER at %lld\n",n); }
    if(!A.isD && A.nR>=2){ int t=A.nR-1;
      if(A.Rz[t]==0 && A.Rk[t]>=2 && A.Rz[t-1]>=0 && A.Rk[t-1]==2) { realscar++; printf("real scar birth at %lld (TM step %lld) z2=%ld\n",n,T,A.Rz[t-1]); }
      int ann = (A.Rk[t-1]%2==0 && A.Rk[t-1]>=4);
      int clean = (A.Rk[t]%2==1 && A.c%4==1 && A.Rk[t-1]%2==1 && A.Rz[t-1]%4==2);
      if(A.Rz[t]==0 && A.Rk[t]>=2 && A.Rz[t-1]>=0 && A.Rk[t-1]>=3){
        nev++; memcpy(&B,&A,sizeof(Cfg)); B.Rk[t-1]=2; long z2=A.Rz[t-1]; long long Tsave=T; Cfg*P=&B;
        if(dump){ fprintf(dump,"P %lld %lld %d %d %ld %ld",n,T,P->isD,P->nL,P->c,P->g); for(int i=0;i<P->nL;i++) fprintf(dump," %ld",P->L[i]); fprintf(dump," | %d",P->nR); for(int i=P->nR-1;i>=0;i--) fprintf(dump," %ld %ld",P->Rk[i],P->Rz[i]); fprintf(dump,"\n"); }
        int r=step(&B); long long s; int out=0;
        for(s=0;s<F;s++){ if(isdanger(&B)){out=1;break;} if(step(&B)){out=3;break;} if(!hasscar(&B)){out=2;break;} }
        T=Tsave; if(ann){ nann++; if(out==1) dann++; }
        if(clean){ ncln++; if(out==1) dcln++; }
        if(out==1){ nd++; printf("DANGER%s%s ev %lld at %lld (TM %lld): k=%ld c=%ld k2=%ld z2=%ld nR=%d nL=%d after %lld\n",ann?" ann":"",clean?" clean":"",nev,n,Tsave,A.Rk[t],A.c,A.Rk[t-1],z2,A.nR,A.nL,s);
          if(dump){ fprintf(dump,"D %lld %d %d %ld %ld",n,B.isD,B.nL,B.c,B.g); for(int i=0;i<B.nL;i++) fprintf(dump," %ld",B.L[i]); fprintf(dump," | %d",B.nR); for(int i=B.nR-1;i>=0;i--) fprintf(dump," %ld %ld",B.Rk[i],B.Rz[i]); fprintf(dump,"\n"); fflush(dump);} }
        else if(out==2) ncl++; else nto++;
      }
    }
    if(step(&A)){ printf("HALT/ODD at %lld\n",n); break; }
    if((n&((1LL<<27)-1))==0 && n) { printf("... ann %lld/%lld clean %lld/%lld ",dann,nann,dcln,ncln); printf("... TM %.3e macro %lld events %lld danger %lld closed %lld timeout %lld nL %d nR %d\n",(double)T,n,nev,nd,ncl,nto,A.nL,A.nR); fflush(stdout);} 
  }
  printf("annihilation plants %lld danger %lld; clean plants %lld danger %lld\n",nann,dann,ncln,dcln); printf("TM steps %lld\n",T); printf("done events %lld danger %lld closed %lld timeout %lld realscar %lld realdanger %lld\n",nev,nd,ncl,nto,realscar,realdanger);
}
