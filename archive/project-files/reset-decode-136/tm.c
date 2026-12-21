// fast TM sim; prints tape snapshot when (state,pos condition) events occur
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
unsigned char tape[N]; int W[6][2],M[6][2],S[6][2];
int main(int argc,char**argv){
  const char*tm=argv[1]; long long maxs=atoll(argv[2]); int evst=argv[3][0]-'A'; int evsym=atoi(argv[4]);
  int mode=atoi(argv[5]); // 0: print on every leftmost-visit in evst; 1: print every event at state evst/sym at hub pos argv[6]
  int hub = argc>6?atoi(argv[6]):0; long long every = argc>7?atoll(argv[7]):1; long long T0=argc>8?atoll(argv[8]):0;
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[2]=='-'){W[s][b]=-1;continue;} W[s][b]=p[0]-'0';M[s][b]=p[1]=='R'?1:-1;S[s][b]=p[2]-'A';}
  long long pos=N/2,lo=pos,hi=pos; int st=0; long long cnt=0;
  for(long long t=0;t<maxs;t++){
    int b=tape[pos];
    if(st==evst&&b==evsym){ int fire=0;
      if(mode==0 && pos<=lo) fire=1;
      if(mode==1 && pos-N/2==hub) fire=1;
      if(fire && t>=T0){ cnt++; if(cnt%every==0){ printf("%lld %lld %lld ",t,cnt,pos-N/2);
        for(long long i=lo;i<=hi;i++){ if(i==pos) putchar('|'); putchar('0'+tape[i]);} putchar('\n');}}
    }
    if(W[st][b]<0){printf("HALT %lld\n",t);return 0;}
    tape[pos]=W[st][b]; pos+=M[st][b]; st=S[st][b];
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
  }
}
