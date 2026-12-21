#include <stdio.h>
#include <stdlib.h>
#define N (1<<23)
static unsigned char t[N];
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
// print smoothed turning points: positions sampled at every step, extremes of runs with hysteresis H
int main(int argc,char**argv){
  long long from=atoll(argv[1]),to=atoll(argv[2]); int H=atoi(argv[3]);
  int h=N/2,s=0,lo=h,hi=h; int dir=1; int ext=h; long long ext_t=0;
  for(long long i=0;i<to;i++){int r=t[h]; if(S[s][r]<0){printf("HALT %lld\n",i);return 0;} t[h]=W[s][r]; h+=M[s][r]; s=S[s][r]; if(h<lo)lo=h; if(h>hi)hi=h;
    if(dir==1){ if(h>ext){ext=h;ext_t=i;} else if(h<ext-H){ if(i>=from) printf("max %lld pos %d (lo %d hi %d)\n",ext_t,ext-lo,0,hi-lo); dir=-1; ext=h; ext_t=i;} }
    else { if(h<ext){ext=h;ext_t=i;} else if(h>ext+H){ if(i>=from) printf("min %lld pos %d (hi %d)\n",ext_t,ext-lo,hi-lo); dir=1; ext=h; ext_t=i;} }
  }
}
