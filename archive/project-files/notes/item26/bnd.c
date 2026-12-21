// at every left-end visit in state E on 0 that starts a phase (block 1^1: E>0 1 0 W), print t, lo, hi and the tape
#include <stdio.h>
#include <stdlib.h>
#define N (1<<22)
int main(int argc,char**argv){
  char*m="1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"; long long steps=atoll(argv[1]);
  int w[6][2],d[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*t=m+7*s+3*b; if(t[2]=='-'){ns[s][b]=-1;continue;} w[s][b]=t[0]-'0'; d[s][b]=t[1]=='R'?1:-1; ns[s][b]=t[2]-'A';}
  unsigned char*tp=calloc(N,1); long o=N/2,p=o,lo=p,hi=p; int st=0;
  for(long long t=0;t<steps;t++){
    int b=tp[p]; if(ns[st][b]<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=w[st][b]; p+=d[st][b]; st=ns[st][b];
    if(p<lo)lo=p; if(p>hi)hi=p;
    if(st==4&&p==lo&&tp[p]==0&&tp[p+1]==1&&tp[p+2]==0){
      printf("%lld %ld %ld ",t+1,p+3-o,hi-o); for(long i=p+3;i<=hi;i++)putchar('0'+tp[i]); putchar('\n');}
  }
}
