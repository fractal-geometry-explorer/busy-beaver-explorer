// Test of the "coin model" for trap states early in the run.
// At checkpoints (share of table used x), right after a fresh transition tau:
//   truth:  r is a trap if, redirecting tau to r, the machine runs L steps on old transitions.
//   model:  r's replay starts at its first visit s_r; it must reproduce the footprint I_r =
//           cells visited during [s_r, j]. k_r = #cells c in I_r where NOT (c blank at s_r and
//           c+Delta never visited now). Coin model: P(trap) ~ 2^-k_r.
// Output per checkpoint: N x V  then histogram over k (0..K-1, K+): count, traps.
// usage: coin N machines L seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define KB 41
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
static long N; static uint8_t *wr,*mvR,*used,*tape; static int32_t *nx; static long ORG;
static long *ulog_p; static uint8_t *ulog_v;
static long trial(int st,long pos,long L){
  long nlog=0,res=-1;
  for(long t=0;t<L;t++){
    int sym=tape[ORG+pos]; long i=2L*st+sym;
    if(!used[i]){res=t;break;}
    if(wr[i]!=sym){ulog_p[nlog]=pos;ulog_v[nlog]=sym;nlog++;tape[ORG+pos]=wr[i];}
    pos+=mvR[i]?1:-1; st=nx[i];
  }
  while(nlog>0){nlog--;tape[ORG+ulog_p[nlog]]=ulog_v[nlog];}
  return res;
}
int main(int argc,char**argv){
  N=atol(argv[1]); long M=atol(argv[2]), L=atol(argv[3]); rs=atol(argv[4])*7777+3;
  double xs[]={0.002,0.005,0.01,0.02,0.05,0.1}; int NX=6;
  long TMAX=20000000; ORG=TMAX+L+8;
  tape=calloc(2*ORG+16,1); int32_t *fv=malloc(4*(2*ORG+16));
  wr=malloc(2*N); mvR=malloc(2*N); used=malloc(2*N); nx=malloc(8*N);
  uint8_t *vis=malloc(N); long *firstv=malloc(8*N); long *lastv=malloc(8*N);
  int32_t *ph=malloc(4*TMAX); int32_t *sh=malloc(4*TMAX); long *kmin=malloc(8*N); long *smin=malloc(8*TMAX), *smax=malloc(8*TMAX);
  ulog_p=malloc(8*L); ulog_v=malloc(L);
  for(long c=0;c<2*ORG+16;c++) fv[c]=-1;
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mvR[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(used,0,2*N); memset(vis,0,N);
    long nused=0,pos=0,lo=0,hi=0; int st=0; vis[0]=1; firstv[0]=0; lastv[0]=0; int k=0; long sincefresh=0, t;
    for(t=0;t<TMAX && k<NX;t++){
      ph[t]=(int32_t)pos; sh[t]=st; if(fv[ORG+pos]<0) fv[ORG+pos]=(int32_t)t;
      int sym=tape[ORG+pos]; long i=2L*st+sym; int fresh=0;
      if(!used[i]){used[i]=1;nused++;fresh=1;sincefresh=0;} else sincefresh++;
      tape[ORG+pos]=wr[i]; pos+=mvR[i]?1:-1; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      int target=nx[i];
      if(fresh && nused>=xs[k]*2*N){
        // suffix min/max of head positions over [s, t]
        smin[t]=smax[t]=ph[t]; for(long u=t-1;u>=0;u--){ smin[u]=ph[u]<smin[u+1]?ph[u]:smin[u+1]; smax[u]=ph[u]>smax[u+1]?ph[u]:smax[u+1]; }
        for(long q=0;q<N;q++) kmin[q]=KB-1;
        for(long s=0;s<=t;s++){ long r=sh[s]; long a=smin[s], b=smax[s], D=pos-ph[s];
          if((b-a+1)-labs(D)>KB+5) continue; long k2=0;
          for(long c=a;c<=b;c++){ int blank_s=(fv[ORG+c]<0 || fv[ORG+c]>=s); int blank_now=(fv[ORG+c+D]<0); if(!(blank_s&&blank_now)) k2++; if(k2>=kmin[r]) break; }
          if(k2<kmin[r]) kmin[r]=k2; }
        long hc[KB]={0}, ht[KB]={0}, V=0;
        for(long r=0;r<N;r++) if(vis[r]){
          V++; long kk=kmin[r];
          nx[i]=(int32_t)r; long e=trial((int)r,pos,L); nx[i]=target;
          hc[kk]++; if(e<0) ht[kk]++;
        }
        printf("H %ld %.3f %ld",N,xs[k],V); for(int q=0;q<KB;q++) printf(" %ld %ld",hc[q],ht[q]); printf("\n"); fflush(stdout);
        k++;
      }
      if(!vis[target]){vis[target]=1;firstv[target]=t+1;} lastv[target]=t+1;
      st=target;
      if(sincefresh>50*N+20000) break;
    }
    // reset tape and first-visit marks over the visited range
    for(long c=lo-2;c<=hi+2;c++){ tape[ORG+c]=0; fv[ORG+c]=-1; }
  }
}
