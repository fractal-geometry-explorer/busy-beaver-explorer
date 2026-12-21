// Path lemma check. At checkpoints (share x of table used), right after a fresh transition,
// for every start time s of a backward window [s, now]:
//   R = range of head positions in the window, footprint shifted to start at the current head,
//   free = shifted footprint cells outside the currently visited interval (blank: match for free),
//   e = R - free  (cells that must match),   coin = those of them holding an unrevealed bit
//   (last writer used exactly once).
// Reports  P_e = sum_s 2^-e,  P_coin = sum_s 2^-coin,  and P_srw = same as P_e for a simple
// random walk of equal length.   usage: path N machines seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
static int32_t *FV; static long FOFF;
static double window_sum(const int32_t *p,long j,long pnow,long lo,long hi,const int32_t *lw,const int32_t *uc,long ORG,double *coinsum){
  // p[0..j] read positions; pnow = next read position. Visited interval [lo,hi].
  double se=0, sc=0; long mn=p[j], mx=p[j];
  for(long s=j;s>=0;s--){
    if(p[s]<mn) mn=p[s]; if(p[s]>mx) mx=p[s];
    long R=mx-mn+1, D=pnow-p[s]; if(R-labs(D)>60) continue;     // weight < 2^-60
    long a=pnow+(mn-p[s]), b=pnow+(mx-p[s]);                     // shifted footprint
    long in_a = a<lo?lo:a, in_b = b>hi?hi:b; long e = in_b>=in_a ? in_b-in_a+1 : 0;
    long e2=e; for(long c=a;c<=b;c++){ if(c>=lo && c<=hi) continue; long oc=p[s]+(c-pnow); int32_t f=FV[FOFF+oc]; if(f>=0 && f<s) e2++; }
    se += ldexp(1.0,-(int)e2);
    if(coinsum){ long c=e2-e; for(long q=in_a;q<=in_b;q++){ int32_t w=lw[ORG+q]; if(w>=0 && uc[w]==1) c++; } sc+=ldexp(1.0,-(int)c); }
  }
  if(coinsum) *coinsum=sc; return se;
}
int main(int argc,char**argv){
  long N=atol(argv[1]), M=atol(argv[2]); rs=atol(argv[3])*1009+11;
  double xs[]={0.005,0.01,0.02,0.05}; int NX=4; long TMAX=20000000, ORG=TMAX+8;
  uint8_t *tape=calloc(2*ORG+16,1); FV=malloc(4*(2*ORG+16)); for(long c=0;c<2*ORG+16;c++) FV[c]=-1; int32_t *lw=malloc(4*(2*ORG+16)); for(long c=0;c<2*ORG+16;c++) lw[c]=-1;
  uint8_t *wr=malloc(2*N),*mv=malloc(2*N); int32_t *nx=malloc(8*N),*uc=malloc(8*N),*ph=malloc(4*TMAX),*q=malloc(4*TMAX);
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mv[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(uc,0,8*N); long nused=0,pos=0,lo=0,hi=0; int st=0,k=0; long sincefresh=0;
    for(long t=0;t<TMAX && k<NX;t++){
      ph[t]=(int32_t)pos; long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym; int fresh=(uc[i]==0);
      if(fresh){nused++;sincefresh=0;} else sincefresh++;
      uc[i]++; tape[c]=wr[i]; lw[c]=(int32_t)i; pos+=mv[i]?1:-1; st=nx[i];
      long vlo=lo, vhi=hi; if(pos<lo)lo=pos; if(pos>hi)hi=pos;   // visited interval of READ cells is [vlo,vhi] (pos not yet read)
      if(fresh && nused>=xs[k]*2*N){
        FOFF=ORG; for(long cc=vlo-2;cc<=vhi+2;cc++) FV[FOFF+cc]=-1; for(long u=0;u<=t;u++) if(FV[FOFF+ph[u]]<0) FV[FOFF+ph[u]]=(int32_t)u;
        double sc; double se=window_sum(ph,t,pos,vlo,vhi,lw,uc,ORG,&sc);
        for(long cc=vlo-2;cc<=vhi+2;cc++) FV[FOFF+cc]=-1;
        // simple random walk of the same length
        long L=t+1; long p=0,slo=0,shi=0; for(long u=0;u<L;u++){ q[u]=(int32_t)p; if(p<slo)slo=p; if(p>shi)shi=p; p+=(rnd()&1)?1:-1; }
        long qlo=q[0],qhi=q[0]; for(long u=0;u<=t;u++){ if(q[u]<qlo)qlo=q[u]; if(q[u]>qhi)qhi=q[u]; }
        for(long cc=qlo-2;cc<=qhi+2;cc++) FV[FOFF+cc]=-1; for(long u=0;u<=t;u++) if(FV[FOFF+q[u]]<0) FV[FOFF+q[u]]=(int32_t)u;
        double sr=window_sum(q,t,p,qlo,qhi,NULL,NULL,0,NULL);
        for(long cc=qlo-2;cc<=qhi+2;cc++) FV[FOFF+cc]=-1;
        printf("P %ld %.3f %ld %.4f %.4f %.4f\n",N,xs[k],t,se,sc,sr); fflush(stdout); k++;
      }
      if(sincefresh>50*N+20000) break;
    }
    for(long cc=lo-2;cc<=hi+2;cc++){tape[ORG+cc]=0; lw[ORG+cc]=-1;}
  }
}
