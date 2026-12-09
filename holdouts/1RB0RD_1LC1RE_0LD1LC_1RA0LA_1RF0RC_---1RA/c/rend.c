// rend TM maxsteps: print tape each time head reaches a new rightmost cell (after step t0), plus last A-at-hub info
#include <stdio.h>
#include <stdlib.h>
#define N (1<<22)
unsigned char tape[N]; int W[6][2],M[6][2],S[6][2];
int main(int argc,char**argv){const char*tm=argv[1]; long long mx=atoll(argv[2]); long long t0=atoll(argv[3]);
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[2]=='-'){W[s][b]=-1;continue;} W[s][b]=p[0]-'0';M[s][b]=p[1]=='R'?1:-1;S[s][b]=p[2]-'A';}
  long long pos=N/2,lo=pos,hi=pos; int st=0;
  for(long long t=0;t<mx;t++){
    int b=tape[pos]; if(W[st][b]<0){printf("HALT %lld\n",t);return 0;}
    tape[pos]=W[st][b]; pos+=M[st][b]; st=S[st][b]; if(pos<lo)lo=pos;
    if(pos>hi){hi=pos; if(t>=t0){ printf("%lld %c %lld %lld ",t+1,'A'+st,pos-N/2,lo-N/2); for(long long i=lo;i<=hi;i++){ if(i==pos) putchar('|'); putchar('0'+tape[i]);} putchar('\n'); fflush(stdout);}}
  }
}
