// orc M STATE MAXSTEPS NEV [stopstate] < lines "LEFTCELLS RIGHTCELLS" (head on first cell of RIGHTCELLS; '-' for empty)
// runs until the NEV-th event "head beyond right end of visited/initial tape in state stopstate (default C)" ; prints "ok steps lefttape" or "halt steps tape" or "timeout"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<21)
static unsigned char tape[N]; static char L[N/2],R[N/2];
int main(int c,char**v){
  int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=v[1]+7*i+3*b; if(t[0]=='-'){S[i][b]=-1;continue;} W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]-'A';}
  int st0=v[2][0]-'A'; long long max=atoll(v[3]); int nev=atoi(v[4]); int ss=c>5?v[5][0]-'A':2;
  while(scanf("%s %s",L,R)==2){
    memset(tape,0,N); long pos=N/2; long nl=strlen(L), nr=strcmp(R,"-")?strlen(R):0;
    for(long i=0;i<nl;i++)tape[pos-nl+i]=L[i]-'0'; for(long i=0;i<nr;i++)tape[pos+i]=R[i]-'0';
    long lo=pos-nl,hi=pos+nr-1; if(hi<pos)hi=pos-1; int st=st0; long long k=0; int ev=0,res=0;
    while(k<max){
      if(pos>hi && st==ss){ if(++ev>nev){res=1;break;} }
      if(pos>hi)hi=pos; if(pos<lo)lo=pos;
      int b=tape[pos]; if(S[st][b]<0){res=2;break;}
      tape[pos]=W[st][b]; pos+=D[st][b]; st=S[st][b]; k++;
    }
    printf("%s %lld ",res==1?"ok":res==2?"halt":"timeout",k);
    for(long i=lo;i<pos;i++)putchar('0'+tape[i]); printf(" %c ",'A'+st); for(long i=pos;i<=hi;i++)putchar('0'+tape[i]); putchar('\n');
  }
}
