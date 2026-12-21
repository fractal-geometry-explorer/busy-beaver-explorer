#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD ; print word right of top hub at each top-level call
#define N 4000000
static unsigned char tape[N];
int main(int argc,char**argv){
  long long maxsteps=atoll(argv[1]);
  int W[6][2]={{1,0},{0,-1},{1,0},{0,0},{1,0},{1,1}};
  int Mv[6][2]={{1,-1},{1,0},{1,-1},{-1,1},{1,1},{-1,1}};
  int Nx[6][2]={{1,0},{2,-1},{3,4},{2,4},{5,1},{0,3}};
  long pos=N/2; int s=0; long lo=pos,hi=pos;
  static long stack[100000]; int sp=0;
  for(long long t=0;t<maxsteps;t++){
    while(sp && pos<=stack[sp-1]-3) sp--;
    if(s==5 && tape[pos-1]==1 && tape[pos-2]==0){
      if(sp==0){
        long h=hi; while(h>pos && tape[h]==0) h--;
        printf("%lld %ld ",t,pos-N/2);
        for(long i=pos;i<=h;i++) putchar('0'+tape[i]);
        putchar('\n'); fflush(stdout);
      }
      stack[sp++]=pos;
    }
    int b=tape[pos];
    if(Nx[s][b]<0){printf("HALT %lld\n",t);return 0;}
    tape[pos]=W[s][b]; int m=Mv[s][b]; s=Nx[s][b]; pos+=m;
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
  }
  return 0;
}
