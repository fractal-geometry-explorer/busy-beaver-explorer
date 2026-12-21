#include <stdio.h>
#include <stdlib.h>
#define N (1<<23)
static unsigned char t[N];
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
// usage: snap step1 step2 ... (ascending). prints "step state pos-lo L|R"
int main(int argc,char**argv){
  int h=N/2,s=0,lo=h,hi=h; long long i=0;
  for(int a=1;a<argc;a++){ long long tgt=atoll(argv[a]);
    for(;i<tgt;i++){int r=t[h]; if(S[s][r]<0){printf("HALT\n");return 0;} t[h]=W[s][r]; h+=M[s][r]; s=S[s][r]; if(h<lo)lo=h; if(h>hi)hi=h;}
    printf("%lld %c %d ",i,'A'+s,h-lo); for(int j=lo;j<h;j++)putchar('0'+t[j]); putchar('|'); for(int j=h;j<=hi;j++)putchar('0'+t[j]); putchar('\n');
  }
}
