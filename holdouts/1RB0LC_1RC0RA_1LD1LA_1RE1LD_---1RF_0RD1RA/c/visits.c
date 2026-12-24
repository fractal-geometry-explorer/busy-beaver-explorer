// visits M MAXSTEPS [STATE]: from the blank tape, print step, state and tape at every visit of a new cell on the right
#include <stdio.h>
#include <stdlib.h>
#define N (1<<22)
static unsigned char tape[N];
int main(int c,char**v){
  int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=v[1]+7*i+3*b; if(t[0]=='-'){S[i][b]=-1;continue;} W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]-'A';}
  long long max=atoll(v[2]); int want=c>3?v[3][0]-'A':-1;
  long pos=N/2,lo=pos,hi=pos-1; int st=0; long long k=0;
  while(k<max){
    if(pos>hi){ if(want<0||st==want){printf("%lld %c ",k,'A'+st); for(long i=lo;i<pos;i++)putchar('0'+tape[i]); putchar('\n');} hi=pos;}
    if(pos<lo)lo=pos;
    int b=tape[pos]; if(S[st][b]<0){printf("HALT %lld\n",k+1);return 0;}
    tape[pos]=W[st][b]; pos+=D[st][b]; st=S[st][b]; k++;
  }
}
