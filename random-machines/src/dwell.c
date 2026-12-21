
// Machine paths: at checkpoints (share x of table used, right after a fresh transition),
// scan back from now; count how many window lengths m have backward range R_m = r (r=1..40).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
int main(int argc,char**argv){
  long N=atol(argv[1]), M=atol(argv[2]); rs=atol(argv[3])*1009+11;
  double xs[]={0.005,0.01,0.02,0.05}; int NX=4; long TMAX=20000000, ORG=TMAX+8;
  uint8_t *tape=calloc(2*ORG+16,1); uint8_t *wr=malloc(2*N),*mv=malloc(2*N); int32_t *nx=malloc(8*N),*uc=malloc(8*N),*ph=malloc(4*TMAX);
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mv[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(uc,0,8*N); long nused=0,pos=0,lo=0,hi=0; int st=0,k=0; long sincefresh=0;
    for(long t=0;t<TMAX && k<NX;t++){
      ph[t]=(int32_t)pos; long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym; int fresh=(uc[i]==0);
      if(fresh){nused++;sincefresh=0;} else sincefresh++;
      uc[i]++; tape[c]=wr[i]; pos+=mv[i]?1:-1; st=nx[i]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(fresh && nused>=xs[k]*2*N){
        long cnt[41]={0}; long mn=ph[t],mx=ph[t];
        for(long s=t;s>=0;s--){ if(ph[s]<mn)mn=ph[s]; if(ph[s]>mx)mx=ph[s]; long R=mx-mn+1; if(R>40) break; cnt[R]++; }
        printf("D %ld %.3f %ld",N,xs[k],t+1); for(int r=1;r<=40;r++) printf(" %ld",cnt[r]); printf("\n"); k++;
      }
      if(sincefresh>50*N+20000) break;
    }
    for(long cc=lo-2;cc<=hi+2;cc++) tape[ORG+cc]=0;
  }
}
