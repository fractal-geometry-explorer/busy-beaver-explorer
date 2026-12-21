#include <stdio.h>
#include <stdlib.h>
#define N (1<<22)
unsigned char tape[N]; int W[6][2],M[6][2],S[6][2];
// snap TM t0 dt n : print tape at t0+k*dt ; optional filter state letter: only print when at time >= target, first time state==X
int main(int argc,char**argv){const char*tm=argv[1]; long long t0=atoll(argv[2]),dt=atoll(argv[3]); int n=atoi(argv[4]);
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[2]=='-'){W[s][b]=-1;continue;} W[s][b]=p[0]-'0';M[s][b]=p[1]=='R'?1:-1;S[s][b]=p[2]-'A';}
  long long pos=N/2,lo=pos,hi=pos; int st=0; long long next=t0; int k=0;
  for(long long t=0;;t++){
    if(t==next){ printf("%lld %c %lld ",t,'A'+st,pos-N/2); for(long long i=lo;i<=hi;i++){ if(i==pos) putchar('|'); putchar('0'+tape[i]);} putchar('\n'); if(++k>=n) return 0; next+=dt;}
    int b=tape[pos]; if(W[st][b]<0){printf("HALT %lld\n",t);return 0;}
    tape[pos]=W[st][b]; pos+=M[st][b]; st=S[st][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;}
}
