// rounds MACHINE STEPS [K]: one line per return of the head to the left end after going K cells away:
// step, steps in the round, left-end cell, furthest cell reached in the round, right-end cell
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int argc,char**argv){
  char*m=argv[1]; long long maxs=atoll(argv[2]); int K=argc>3?atoi(argv[3]):50;
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*c=m+s*7+r*3;
    if(c[0]=='-'){nx[s][r]=-1;wr[s][r]=1;mv[s][r]=1;}else{wr[s][r]=c[0]-'0';mv[s][r]=c[1]=='R'?1:-1;nx[s][r]=c[2]-'A';}}
  long pos=N/2,lo=pos,hi=pos; int st=0; long mx=pos; int away=0; long long last=0;
  for(long long step=0;step<maxs;step++){int r=tape[pos];int n=nx[st][r];if(n<0){printf("HALT %lld\n",step);return 0;}
    tape[pos]=wr[st][r];pos+=mv[st][r];st=n;
    if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(pos>mx)mx=pos;
    if(pos>lo+K)away=1;
    if(pos<=lo+1&&away){printf("%lld %lld %ld %ld %ld\n",step,step-last,lo-N/2,mx-N/2,hi-N/2);away=0;mx=pos;last=step;}
  }
}
