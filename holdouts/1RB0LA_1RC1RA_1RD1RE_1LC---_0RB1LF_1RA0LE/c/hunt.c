// Halt hunt on the token machine of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE (same step function as c/plant.c),
// with the longrun checkpoint contract. Logs every stop at a defect (E), every visit to an interior lone 1 (V),
// Danger and the halt. usage: ./hunt TARGET_TM_STEPS   (state in $LR_CKPT/state.txt, rewritten by rename)
#include <time.h>
#include <signal.h>
#include <unistd.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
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
static long long n=0; static char*ev; static size_t evlen=0, evcap=0; static int danger=0, halted=0;
static volatile sig_atomic_t term=0; static void onterm(int s){ term=1; }
static void logev(const char*fmt,...){ va_list ap; if(evlen+400>evcap){ evcap=evcap?evcap*2:1<<20; ev=realloc(ev,evcap);} va_start(ap,fmt); evlen+=vsnprintf(ev+evlen,400,fmt,ap); va_end(ap); }
static int chg_total(Cfg*x,int*left){ int m=0; for(int i=0;i<x->nL;i++) if(x->L[i]%4==0) m++; *left=m; for(int i=0;i<x->nR;i++){ if(x->Rk[i]%2==0) m++; if(x->Rz[i]>=0&&x->Rz[i]%4==0) m++; } return m; }
static void save(const char*dir){
  char tmp[4096],fin[4096]; snprintf(tmp,sizeof tmp,"%s/state.txt.tmp",dir); snprintf(fin,sizeof fin,"%s/state.txt",dir);
  FILE*f=fopen(tmp,"w"); if(!f){perror("ckpt");exit(1);}
  fprintf(f,"S %lld %lld %d %d %d %d %ld %ld",n,T,danger,halted,A.isD,A.nL,A.c,A.g); for(int i=0;i<A.nL;i++) fprintf(f," %ld",A.L[i]);
  fprintf(f," | %d",A.nR); for(int i=0;i<A.nR;i++) fprintf(f," %ld %ld",A.Rk[i],A.Rz[i]); fprintf(f,"\n");
  fwrite(ev,1,evlen,f); fprintf(f,"END %zu\n",evlen);
  fflush(f); fsync(fileno(f)); fclose(f); if(rename(tmp,fin)){perror("rename");exit(1);}
  snprintf(tmp,sizeof tmp,"%s/PROGRESS.tmp",dir); snprintf(fin,sizeof fin,"%s/PROGRESS",dir); f=fopen(tmp,"w");
  if(f){ long ne=0; for(size_t i=0;i<evlen;i++) if(ev[i]=='\n') ne++; unsigned long long h=1469598103934665603ULL; for(int i=0;i<A.nL;i++) h=(h^A.L[i])*1099511628211ULL; for(int i=0;i<A.nR;i++) h=((h^A.Rk[i])*1099511628211ULL^A.Rz[i])*1099511628211ULL;
    fprintf(f,"TM steps %lld (%.3e), macro %lld, log lines %ld, danger %d, halted %d, nL %d nR %d digest %016llx\n",T,(double)T,n,ne,danger,halted,A.nL,A.nR,h); fclose(f); rename(tmp,fin); }
}
static void load(const char*dir){
  char p[4096]; snprintf(p,sizeof p,"%s/state.txt",dir); FILE*f=fopen(p,"r"); if(!f){ A.isD=1; A.nL=0; A.c=3; A.g=-1; A.nR=0; T=3; return; }
  char tag; if(fscanf(f," %c %lld %lld %d %d %d %d %ld %ld",&tag,&n,&T,&danger,&halted,&A.isD,&A.nL,&A.c,&A.g)!=9||tag!='S'){fprintf(stderr,"bad checkpoint\n");exit(1);}
  for(int i=0;i<A.nL;i++) if(fscanf(f,"%ld",&A.L[i])!=1) exit(1);
  if(fscanf(f," | %d",&A.nR)!=1) exit(1);
  for(int i=0;i<A.nR;i++) if(fscanf(f,"%ld %ld",&A.Rk[i],&A.Rz[i])!=2) exit(1);
  int ch=fgetc(f); (void)ch; long pos=ftell(f); fseek(f,0,SEEK_END); long end=ftell(f); fseek(f,pos,SEEK_SET);
  evcap=end-pos+(1<<20); ev=malloc(evcap); evlen=fread(ev,1,end-pos,f); fclose(f);
  char*e=NULL; for(long i=(long)evlen-2;i>=0;i--) if(i==0||ev[i-1]=='\n'){ e=ev+i; break; }
  if(!e||strncmp(e,"END ",4)||(size_t)atol(e+4)!=(size_t)(e-ev)){fprintf(stderr,"bad checkpoint tail\n");exit(1);}
  evlen=e-ev; printf("resumed at macro %lld TM %lld\n",n,T);
}
static void event(void){ /* A is at S on a defect or a lone 1 */
  if(A.nR<2) return; int t=A.nR-1;
  if(A.Rz[t]==0){ int l; int tot=chg_total(&A,&l);
    logev("E %lld %lld c %ld k %ld k2 %ld z2 %ld nL %d nR %d chL %d chTot %d\n",n,T,A.c,A.Rk[t],A.Rk[t-1],A.Rz[t-1],A.nL,A.nR,l,tot);
    if(A.Rk[t]%2==0||A.c%4==3){ /* a pair or a charged open block: keep the whole configuration */
      if(evlen+40*(size_t)(A.nL+A.nR)+400>evcap){ evcap=evcap*2+40*(size_t)(A.nL+A.nR)+400; ev=realloc(ev,evcap); }
      evlen+=sprintf(ev+evlen,"P %lld %lld %d %d %ld %ld",n,T,A.isD,A.nL,A.c,A.g); for(int i=0;i<A.nL;i++) evlen+=sprintf(ev+evlen," %ld",A.L[i]);
      evlen+=sprintf(ev+evlen," | %d",A.nR); for(int i=A.nR-1;i>=0;i--) evlen+=sprintf(ev+evlen," %ld %ld",A.Rk[i],A.Rz[i]); evlen+=sprintf(ev+evlen,"\n"); }
    if(A.Rk[t]>=2&&A.Rk[t-1]==1&&A.Rz[t-1]>=0){ danger++; logev("DANGER %lld %lld\n",n,T); } }
  if(A.Rk[t]==1 && A.Rz[t]>=0) logev("V %lld %lld c %ld z %ld nL %d nR %d\n",n,T,A.c,A.Rz[t],A.nL,A.nR);
}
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
int main(int argc,char**argv){
  double target=atof(argc>1?argv[1]:"1e15"); long long tstop=(long long)target; const char*dir=getenv("LR_CKPT")?getenv("LR_CKPT"):".";
  load(dir); signal(SIGTERM,onterm); time_t last=time(0); long long next=n+(1LL<<22);
  while(!halted && T<tstop){
    fast(next,tstop); if(T>=tstop) break;
    if(n>=next){ next=n+(1LL<<22); if(A.nL>CAP/2||A.nR>CAP/2){fprintf(stderr,"capacity\n");exit(1);}
      if(term||time(0)-last>=240){ save(dir); last=time(0); if(term) return 10; } continue; }
    if(!A.isD) event();
    int r=step(&A); if(r){ halted=r; logev("%s %lld %lld\n",r==1?"HALT":"ODD",n,T); break; }
    n++;
  }
  save(dir); printf("FINAL TM %lld macro %lld danger %d halted %d\n",T,n,danger,halted); return 0;
}
