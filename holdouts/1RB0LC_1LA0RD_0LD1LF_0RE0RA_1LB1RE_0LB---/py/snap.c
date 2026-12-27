// usage: snap TNF steps startstate recstate side(L/R)  -> prints tape lo..hi at each new record on that side in recstate
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int c,char**v){
  int w[6][2],mv[6][2],ns[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=v[1]+7*i+3*b; if(t[0]=='-'){ns[i][b]=-1;continue;} w[i][b]=t[0]-'0';mv[i][b]=t[1]=='R'?1:-1;ns[i][b]=t[2]-'A';}
  long long T=atof(v[2]); int st=v[3][0]-'A'; int rs=v[4][0]-'A'; int side=v[5][0];
  long pos=N/2,lo=pos,hi=pos;
  for(long long t=0;t<T;t++){
    int b=tape[pos]; if(ns[st][b]<0){printf("HALT %lld\n",t);return 0;}
    tape[pos]=w[st][b]; pos+=mv[st][b]; st=ns[st][b];
    if(pos<lo){lo=pos; if(side=='L'&&st==rs){printf("%lld ",t+1);for(long i=lo;i<=hi;i++)putchar('0'+tape[i]);putchar('\n');}}
    else if(pos>hi){hi=pos; if(side=='R'&&st==rs){printf("%lld ",t+1);for(long i=lo;i<=hi;i++)putchar('0'+tape[i]);putchar('\n');}}
  }
  return 0;}
