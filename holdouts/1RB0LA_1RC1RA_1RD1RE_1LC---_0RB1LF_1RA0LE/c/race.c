// Token machine of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE (README "The charge life cycle"; same step function as
// c/plant.c): tools for README "The race as two counters".
//   gcc -O2 -o race c/race.c
//   ./race events 1.3e11 > events.txt      E line: every real stop S at a defect (c, defect chain k, next chain k2, its gap
//                                          z2 (-1 = blank end), sizes, charged left blocks, charged tokens in all);
//                                          V line: every real visit to an interior lone 1 (about 11 minutes)
//   ./race dump n1 n2 ... > cfgs.txt       the real configuration at macro steps n1 < n2 < ... (P lines as in c/plant.c)
//   ./race follow 4e10 < cfgs.txt          follow each P line until Danger, a halt or the limit; prints scar births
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
static int isdanger(Cfg*x){ if(x->isD||x->nR<2) return 0; int t=x->nR-1; return x->Rz[t]==0 && x->Rk[t]>=2 && x->Rk[t-1]==1 && x->Rz[t-1]>=0; }
static int hasscar(Cfg*x) __attribute__((unused));
static int hasscar(Cfg*x){ for(int i=0;i<x->nR;i++) if(x->Rk[i]==1&&x->Rz[i]>=0) return 1; return x->isD&&x->c==2&&x->g>=0; }
static Cfg A;
static int chg_total(Cfg*x,int*left){ int n=0; for(int i=0;i<x->nL;i++) if(x->L[i]%4==0) n++; *left=n; for(int i=0;i<x->nR;i++){ if(x->Rk[i]%2==0) n++; if(x->Rz[i]>=0&&x->Rz[i]%4==0) n++; } return n; }
static void dumpc(Cfg*P,long long n){ printf("P %lld %lld %d %d %ld %ld",n,T,P->isD,P->nL,P->c,P->g); for(int i=0;i<P->nL;i++) printf(" %ld",P->L[i]); printf(" | %d",P->nR); for(int i=P->nR-1;i>=0;i--) printf(" %ld %ld",P->Rk[i],P->Rz[i]); printf("\n"); }
static void start(void){ A.isD=1; A.nL=0; A.c=3; A.g=-1; A.nR=0; T=3; }
int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage: race events N | race dump n1 n2 ... | race follow LIMIT < cfgs\n"); return 1; }
  if(!strcmp(argv[1],"events")){
    long long N=atof(argv[2]); start();
    for(long long n=0;n<N;n++){
      if(!A.isD && A.nR>=2){ int t=A.nR-1;
        if(A.Rz[t]==0){ int l; int tot=chg_total(&A,&l);
          printf("E %lld %lld c %ld k %ld k2 %ld z2 %ld nL %d nR %d chL %d chTot %d\n",n,T,A.c,A.Rk[t],A.Rk[t-1],A.Rz[t-1],A.nL,A.nR,l,tot); }
        if(A.Rk[t]==1 && A.Rz[t]>=0) printf("V %lld %lld c %ld z %ld nL %d nR %d\n",n,T,A.c,A.Rz[t],A.nL,A.nR);
      }
      if(step(&A)){ printf("HALT/ODD at %lld\n",n); break; }
    }
    printf("TM steps %lld\n",T); return 0;
  }
  if(!strcmp(argv[1],"dump")){
    start(); int ai=2; long long next=atoll(argv[ai]);
    for(long long n=0;;n++){
      if(n==next){ dumpc(&A,n); ai++; if(ai>=argc) break; next=atoll(argv[ai]); }
      if(step(&A)){ printf("HALT/ODD at %lld\n",n); break; }
    }
    return 0;
  }
  long long lim=atof(argv[2]); char*line=malloc(1<<24);
  while(fgets(line,1<<24,stdin)){
    if(line[0]!='P') continue; char*p=line+1; long long n=strtoll(p,&p,10); strtoll(p,&p,10);
    A.isD=strtol(p,&p,10); A.nL=strtol(p,&p,10); A.c=strtol(p,&p,10); A.g=strtol(p,&p,10);
    for(int i=0;i<A.nL;i++) A.L[i]=strtol(p,&p,10);
    while(*p==' '||*p=='|') p++;
    A.nR=strtol(p,&p,10);
    for(int i=A.nR-1;i>=0;i--){ A.Rk[i]=strtol(p,&p,10); A.Rz[i]=strtol(p,&p,10); }
    T=0; long long s; int out=0; long long births=0;
    for(s=0;s<lim;s++){ if(isdanger(&A)){out=1;break;}
      if(!A.isD&&A.nR>=2){ int t=A.nR-1; if(A.Rz[t]==0&&A.Rk[t]>=2&&A.Rz[t-1]>=0&&A.Rk[t-1]==2){ births++; printf("  id %lld: scar birth at +%lld macro steps, defect chain k=%ld, c=%ld, gap %ld\n",n,s,A.Rk[t],A.c,A.Rz[t-1]); } }
      int r=step(&A); if(r){out=2+r;break;} }
    printf("id %lld: %s after %lld macro steps (%lld TM steps), scar births %lld\n",n,out==1?"DANGER":out==0?"limit":out==3?"HALT":"ODD",s,T,births); fflush(stdout);
  }
  return 0;
}
