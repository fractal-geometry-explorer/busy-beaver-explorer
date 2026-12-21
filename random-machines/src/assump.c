// Measure the quantities the proof outline needs, at small shares x of the table used:
//  (a) share of visited states with BOTH transitions used
//  (b) share of written cells whose last writer transition has been used exactly once (coin cells)
//  (d) share of steps so far that used an old (already used) transition; and mean range of
//      history windows of m steps vs a simple random walk (sqrt(8m/pi))
// usage: assump N machines seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
int main(int argc,char**argv){
  long N=atol(argv[1]), M=atol(argv[2]); rs=atol(argv[3])*31+7;
  double xs[]={0.002,0.005,0.01,0.02,0.05}; int NX=5; long TMAX=50000000, ORG=TMAX+8;
  uint8_t *tape=calloc(2*ORG+16,1); int32_t *lw=malloc(4*(2*ORG+16)); for(long c=0;c<2*ORG+16;c++) lw[c]=-1;
  uint8_t *wr=malloc(2*N),*mv=malloc(2*N); int32_t *nx=malloc(8*N); int32_t *uc=malloc(8*N); int32_t *ph=malloc(4*TMAX);
  long ms[]={10,100,1000};
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mv[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(uc,0,8*N);
    long nused=0,pos=0,lo=0,hi=0,oldsteps=0; int st=0,k=0; long sincefresh=0;
    for(long t=0;t<TMAX && k<NX;t++){
      ph[t]=(int32_t)pos; long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym; int fresh=(uc[i]==0);
      if(fresh){nused++;sincefresh=0;} else {oldsteps++; sincefresh++;}
      uc[i]++; tape[c]=wr[i]; lw[c]=(int32_t)i; pos+=mv[i]?1:-1; if(pos<lo)lo=pos; if(pos>hi)hi=pos; st=nx[i];
      if(fresh && nused>=xs[k]*2*N){
        long V=0,full=0; for(long q=0;q<N;q++){ int a=uc[2*q]>0,b=uc[2*q+1]>0; if(a||b){V++; if(a&&b) full++;} }
        long wc=0,coin=0; for(long cc=lo;cc<=hi;cc++){ int32_t e=lw[ORG+cc]; if(e>=0){wc++; if(uc[e]==1) coin++;} }
        printf("A %ld %.3f %ld %.4f %.4f %.4f",N,xs[k],t+1,(double)full/V,(double)coin/wc,(double)oldsteps/(t+1));
        for(int q=0;q<3;q++){ long mm=ms[q]; double sr=0; long nw=0;
          for(long s=0;s+mm<=t;s+= (mm>100? mm/4 : 1)){ long a=ph[s],b=ph[s]; for(long u=s;u<s+mm;u++){ if(ph[u]<a)a=ph[u]; if(ph[u]>b)b=ph[u]; } sr+=b-a+1; nw++; }
          printf(" %.2f %.2f", nw? sr/nw : -1.0, sqrt(8.0*mm/M_PI)); }
        printf("\n"); k++;
      }
      if(sincefresh>50*N+20000) break;
    }
    for(long cc=lo-2;cc<=hi+2;cc++){tape[ORG+cc]=0; lw[ORG+cc]=-1;}
  }
}
