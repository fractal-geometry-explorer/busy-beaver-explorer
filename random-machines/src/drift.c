
// Machines still exploring at XMAX: (1) mean squared displacement of the head over lags m, divided by m;
// (2) each copied run: its displacement vs the displacement the original history made over the same number of
// steps starting at the target state's first visit (a pure replay gives equal values).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
int main(int argc,char**argv){
  long N=atol(argv[1]),M=atol(argv[2]); double XMAX=atof(argv[3]); rs=atol(argv[4])*37+1;
  long lags[6]={1,10,100,1000,10000,100000}; double msd[6]={0},cnt[6]={0};
  long TMAX=20000000, ORG=TMAX+8; uint8_t *tape=calloc(2*ORG+16,1),*wr=malloc(2*N),*mv=malloc(2*N);
  int32_t *nx=malloc(8*N),*uc=malloc(8*N),*ph=malloc(4*TMAX); long *fvs=malloc(8*N);
  long runs=0, equal=0; double sum_run=0,sum_hist=0,sum_rr=0,sum_hh=0,sum_rh=0;
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mv[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(uc,0,8*N); for(long q=0;q<N;q++) fvs[q]=-1; fvs[0]=0;
    long nused=0,pos=0,lo=0,hi=0,t; int st=0; long sf=0; long rstart=-1, rtarget=-1, rpos=0;
    long l_runs=0,l_eq=0; double l_r=0,l_h=0,l_rr=0,l_hh=0,l_rh=0;
    for(t=0;t<TMAX&&nused<XMAX*2*N;t++){
      ph[t]=(int32_t)pos; long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym; int fresh=(uc[i]==0);
      if(!fresh && rstart<0){ rstart=t; rtarget=st; rpos=pos; }
      if(fresh && rstart>=0){ long len=t-rstart; long s0=fvs[rtarget]; if(s0>=0 && s0+len<rstart){
          double dr=pos-rpos, dh=ph[s0+len]-ph[s0]; l_runs++; if(dr==dh) l_eq++; l_r+=dr; l_h+=dh; l_rr+=dr*dr; l_hh+=dh*dh; l_rh+=dr*dh; }
        rstart=-1; }
      if(fresh){nused++;sf=0;} else sf++; uc[i]++; tape[c]=wr[i]; pos+=mv[i]?1:-1; int nst=nx[i]; if(fvs[nst]<0) fvs[nst]=t+1; st=nst;
      if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(sf>50*N+20000) break;
    }
    if(nused>=XMAX*2*N){
      for(int q=0;q<6;q++){ long L=lags[q]; if(t<=L) continue; long step = (t-L)/20000+1; for(long u=0;u+L<t;u+=step){ double dd=ph[u+L]-ph[u]; msd[q]+=dd*dd/L; cnt[q]+=1; } }
      runs+=l_runs; equal+=l_eq; sum_run+=l_r; sum_hist+=l_h; sum_rr+=l_rr; sum_hh+=l_hh; sum_rh+=l_rh;
    }
    for(long cc=lo-2;cc<=hi+2;cc++) tape[ORG+cc]=0;
  }
  printf("MSD"); for(int q=0;q<6;q++) printf(" %ld %.4f %.0f",lags[q],cnt[q]?msd[q]/cnt[q]:-1,cnt[q]); printf("\n");
  double corr=(sum_rh/runs-(sum_run/runs)*(sum_hist/runs))/sqrt((sum_rr/runs-(sum_run/runs)*(sum_run/runs))*(sum_hh/runs-(sum_hist/runs)*(sum_hist/runs)));
  printf("RUNS %ld %.4f %.4f %.4f\n",runs,(double)equal/runs,corr,sum_rr/runs);
}
