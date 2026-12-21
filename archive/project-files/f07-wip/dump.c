// dump MACHINE MAXSTEPS FROM KIND : print tape at events with step>=FROM.
// KIND: L = head arrives at new-or-equal leftmost cell extreme (pos==lo after move left & turning), R = at hi, T = every turn
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int c,char**v){
  int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=v[1]+7*i+3*b; if(t[0]=='-'){S[i][b]=-1;W[i][b]=0;D[i][b]=1;}else{W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]-'A';}}
  long long max=atoll(v[2]),from=atoll(v[3]);char kind=v[4][0];long long lines=c>5?atoll(v[5]):1000000;
  long pos=N/2,lo=pos,hi=pos;int st=0,d=1;
  for(long long k=1;k<=max;k++){
    int b=tape[pos];int ns=S[st][b];
    if(ns<0){printf("HALT %lld\n",k);return 0;}
    tape[pos]=W[st][b];int nd=D[st][b];
    int ev=0;
    if(nd!=d){ if(kind=='T')ev=1; else if(kind=='L'&&nd==1&&pos==lo)ev=1; else if(kind=='R'&&nd==-1&&pos==hi)ev=1; }
    if(ev&&k>=from&&lines-->0){
      printf("%lld %c %ld ",k,'A'+ns,pos-lo);
      for(long i=lo;i<=hi;i++)putchar('0'+tape[i]);
      putchar('\n');
    }
    d=nd;pos+=nd;st=ns;if(pos<lo)lo=pos;if(pos>hi)hi=pos;
  }
  return 0;
}
