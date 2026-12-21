#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char t[N];
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
// print step of first right-expansion after a left-expansion (= start of refill), plus #left expansions in between
int main(int argc,char**argv){
  long long to=atoll(argv[1]);
  int h=N/2,s=0,lo=h,hi=h; int lexp=0; int lastL=1;
  for(long long i=0;i<to;i++){int r=t[h]; if(S[s][r]<0){printf("HALT %lld\n",i);return 0;} t[h]=W[s][r]; h+=M[s][r]; s=S[s][r];
    if(h<lo){lo=h;lexp++;lastL=1;}
    if(h>hi){hi=h; if(lastL){printf("%lld %d %d\n",i,lexp,hi-lo);lexp=0;lastL=0;}}
  }
}
