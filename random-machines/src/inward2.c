
// Inward bias of moves: for each step, compare the move direction with the direction toward the
// middle of the head's range over the previous K steps. Separately for fresh and copied (old) steps.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
int main(int argc,char**argv){
  long N=atol(argv[1]), M=atol(argv[2]); double XMAX=atof(argv[3]); rs=atol(argv[4])*131+9;
  long Ks[3]={10,100,1000}; long TMAX=20000000, ORG=TMAX+8;
  uint8_t *tape=calloc(2*ORG+16,1); uint8_t *wr=malloc(2*N),*mv=malloc(2*N); int32_t *nx=malloc(8*N),*uc=malloc(8*N),*ph=malloc(4*TMAX);
  // acc[kind][K]: n, sum(move*inward), n_edge (at min or max of window), sum(move*inward | at edge)
  double acc[2][3][4]; memset(acc,0,sizeof acc); double tmp[2][3][4];
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mv[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(uc,0,8*N); memset(tmp,0,sizeof tmp); long nused=0,pos=0,lo=0,hi=0; int st=0; long sincefresh=0;
    for(long t=0;t<TMAX && nused<XMAX*2*N;t++){
      ph[t]=(int32_t)pos; long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym; int fresh=(uc[i]==0);
      if(fresh){nused++;sincefresh=0;} else sincefresh++;
      int d = mv[i]?1:-1;
      for(int q=0;q<3;q++){ long K=Ks[q]; if(t<K) continue; long a=ph[t],b=ph[t];
        for(long u=t-K;u<t;u++){ if(ph[u]<a)a=ph[u]; if(ph[u]>b)b=ph[u]; }
        long twice_mid=a+b, twice_pos=2*pos; int inward = twice_pos<twice_mid?1:(twice_pos>twice_mid?-1:0);
        double *A=tmp[fresh?0:1][q]; A[0]+=1; A[1]+=d*inward; if(pos==a||pos==b){ A[2]+=1; A[3]+=d*inward; } }
      uc[i]++; tape[c]=wr[i]; pos+=d; st=nx[i]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(sincefresh>50*N+20000) break;
    }
    if(nused>=XMAX*2*N) for(int a=0;a<2;a++)for(int b=0;b<3;b++)for(int z=0;z<4;z++) acc[a][b][z]+=tmp[a][b][z];
    for(long cc=lo-2;cc<=hi+2;cc++) tape[ORG+cc]=0;
  }
  for(int k=0;k<2;k++) for(int q=0;q<3;q++){ double *A=acc[k][q];
    printf("%ld %s %ld %.0f %.5f %.0f %.5f\n",N,k?"copied":"fresh",Ks[q],A[0],A[0]?A[1]/A[0]:0,A[2],A[2]?A[3]/A[2]:0); }
}
