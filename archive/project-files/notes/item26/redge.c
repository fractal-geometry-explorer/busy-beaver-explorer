// print right-end record visits: step state pos and tape (from right end leftwards, first W cells)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<26)
int main(int argc,char**argv){
  char*m=argv[1]; long long steps=atoll(argv[2]); int W=argc>3?atoi(argv[3]):200;
  int w[6][2],d[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*t=m+7*s+3*b; if(t[2]=='-'){ns[s][b]=-1;continue;} w[s][b]=t[0]-'0'; d[s][b]=t[1]=='R'?1:-1; ns[s][b]=t[2]-'A';}
  unsigned char*tp=calloc(N,1); long p=N/2,lo=p,hi=p; int st=0;
  for(long long t=0;t<steps;t++){
    int b=tp[p]; if(ns[st][b]<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=w[st][b]; p+=d[st][b]; st=ns[st][b];
    if(p<lo)lo=p;
    if(p>hi){hi=p; printf("%lld %c %ld ",t+1,'A'+st,hi-lo); for(long i=p-1;i>=lo&&i>p-1-W;i--)putchar('0'+tp[i]); putchar('\n');}
  }
}
