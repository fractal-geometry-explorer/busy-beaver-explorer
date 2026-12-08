// T25 (1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC): print each refill start (first right-end growth after a gap of more
// than GAP steps) with the number of left-end extensions since the previous one.
// usage: gcc -O2 -o t25refills t25refills.c && ./t25refills 1000000000 50000
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char t[N];
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
int main(int argc,char**argv){
  long long to=atoll(argv[1]); long long gap=atoll(argv[2]);
  int h=N/2,s=0,lo=h,hi=h; int lexp=0; long long lastR=0;
  for(long long i=0;i<to;i++){int r=t[h]; if(S[s][r]<0){printf("HALT %lld\n",i);return 0;} t[h]=W[s][r]; h+=M[s][r]; s=S[s][r];
    if(h<lo){lo=h;lexp++;}
    if(h>hi){hi=h; if(i-lastR>gap){printf("%lld %d %d\n",i,lexp,hi-lo);lexp=0;} lastR=i;}
  }
}
