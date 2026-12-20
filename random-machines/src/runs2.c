
// Copied-move runs during exploration (machines still exploring at XMAX of the table).
// A run = maximal stretch of consecutive steps that reuse old transitions. For each run, record
// the head's side relative to the middle of its range over the previous K=100 steps (inward
// direction), the run's first move, its length, and its total displacement.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
int main(int argc,char**argv){
  long N=atol(argv[1]), M=atol(argv[2]); double XMAX=atof(argv[3]); rs=atol(argv[4])*97+3; long K=100;
  long TMAX=20000000, ORG=TMAX+8;
  uint8_t *tape=calloc(2*ORG+16,1); uint8_t *wr=malloc(2*N),*mv=malloc(2*N); int32_t *nx=malloc(8*N),*uc=malloc(8*N),*ph=malloc(4*TMAX);
  long cap=4000000; int8_t *Rin=malloc(cap),*Rfirst=malloc(cap); int32_t *Rlen=malloc(4*cap),*Rdisp=malloc(4*cap),*Rdist=malloc(4*cap),*Rrange=malloc(4*cap); int64_t *stamp=calloc(2*N,8); long runid=0, rdist=0, rlo=0, rhi=0; long nr=0;
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mv[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(uc,0,8*N); long nused=0,pos=0,lo=0,hi=0; int st=0; long sincefresh=0; long start_nr=nr;
    long runlen=0, runstart=0; int runin=0, runfirst=0;
    for(long t=0;t<TMAX && nused<XMAX*2*N;t++){
      ph[t]=(int32_t)pos; long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym; int fresh=(uc[i]==0); int d=mv[i]?1:-1;
      if(!fresh){
        if(runlen==0 && t>=K){ long a=ph[t],b=ph[t]; for(long u=t-K;u<t;u++){ if(ph[u]<a)a=ph[u]; if(ph[u]>b)b=ph[u]; }
          runin = 2*pos<a+b?1:(2*pos>a+b?-1:0); runfirst=d; runstart=pos; runlen=1; runid++; rdist=0; rlo=rhi=pos; }
        else if(runlen>0) runlen++;
        if(runlen>0){ if(stamp[i]!=runid){stamp[i]=runid; rdist++;} long np_=pos+d; if(np_<rlo)rlo=np_; if(np_>rhi)rhi=np_; }
      } else if(runlen>0){ if(nr<cap){Rin[nr]=runin;Rfirst[nr]=runfirst;Rlen[nr]=runlen;Rdisp[nr]=(int32_t)(pos-runstart);Rdist[nr]=(int32_t)rdist;Rrange[nr]=(int32_t)(rhi-rlo+1);nr++;} runlen=0; }
      if(fresh){nused++;sincefresh=0;} else sincefresh++;
      uc[i]++; tape[c]=wr[i]; pos+=d; st=nx[i]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(sincefresh>50*N+20000) break;
    }
    if(nused<XMAX*2*N) nr=start_nr;      // keep only machines still exploring at XMAX
    for(long cc=lo-2;cc<=hi+2;cc++) tape[ORG+cc]=0;
  }
  for(long k=0;k<nr;k++) printf("%d %d %d %d %d %d\n",Rin[k],Rfirst[k],Rlen[k],Rdisp[k],Rdist[k],Rrange[k]);
}
