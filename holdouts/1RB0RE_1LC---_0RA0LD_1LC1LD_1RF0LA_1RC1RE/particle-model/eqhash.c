// Translation-invariant tape hash at each sweep start; writes uint64 hashes (and step) to a file.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1<<23)
static uint8_t t[N]; static uint64_t pw[N], ipw[N];
int main(int c,char**v){
  int s=atoi(v[1]); long long steps=atoll(v[2]); FILE*f=fopen(v[3],"wb");
  uint64_t r=0x9E3779B97F4A7C15ULL|1, ri=r; for(int i=0;i<6;i++) ri*=2-r*ri; // inverse mod 2^64
  pw[0]=ipw[0]=1; for(long i=1;i<N;i++){pw[i]=pw[i-1]*r; ipw[i]=ipw[i-1]*ri;}
  long p=N/2,lo=p,hi=p; long long ev=0; uint64_t H=0;
  for(long long k=0;k<steps;k++){
    int x=t[p];
    if(s==5 && p-lo<=8 && t[p-1]==1){ int ok=1; for(long i=lo-1;i<p-1;i++) if(t[i]){ok=0;break;}
      if(ok){ uint64_t h=H*ipw[p]; uint64_t rec[2]={h,(uint64_t)k}; fwrite(rec,8,2,f); ev++; } }
    int nx=Nx[s][x]; if(nx<0){printf("HALT %lld\n",k);break;}
    int w=W[s][x]; if(w!=x){ if(w) H+=pw[p]; else H-=pw[p]; t[p]=w; }
    p+=Mv[s][x]; s=nx; if(p<lo)lo=p; if(p>hi)hi=p;
    if(p<10||p>N-10){printf("OOB %lld\n",k);break;}
  }
  fclose(f); printf("s=%d ev=%lld lo=%ld hi=%ld\n",c,ev,N/2-lo,hi-N/2);
}
