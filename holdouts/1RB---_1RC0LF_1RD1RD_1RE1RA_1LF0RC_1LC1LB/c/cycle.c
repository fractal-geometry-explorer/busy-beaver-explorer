// orc2 M MAXSTEPS : stdin lines "L S R" (head on first cell of R, state S; '-' = empty). Runs until the next F-entry event:
// state F, just moved left, cells right of head are 0100(10[01])*101 then blank to the right end. Prints "ev|halt|timeout steps L S R".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char tape[N]; static char L[N/2],R[N/2],SS[8];
int main(int c,char**v){
  int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=v[1]+7*i+3*b; if(t[0]=='-'){S[i][b]=-1;continue;} W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]-'A';}
  long long max=atoll(v[2]);
  while(scanf("%s %s %s",L,SS,R)==3){
    long nl=strcmp(L,"-")?strlen(L):0, nr=strcmp(R,"-")?strlen(R):0;
    long pos=N/2; long lo=pos-nl,hi=pos+nr-1; if(hi<pos)hi=pos;
    memset(tape+lo-8,0,nl+nr+16);
    for(long i=0;i<nl;i++)tape[lo+i]=L[i]-'0'; for(long i=0;i<nr;i++)tape[pos+i]=R[i]-'0';
    int st=SS[0]-'A'; long long k=0; int res=0;
    while(k<max){
      int b=tape[pos]; if(S[st][b]<0){res=2;break;}
      tape[pos]=W[st][b]; int d=D[st][b]; pos+=d; st=S[st][b]; k++;
      if(pos>hi){hi=pos;tape[hi+1]=0;} if(pos<lo){lo=pos;tape[lo-1]=0;}
      if(st==5&&d<0&&tape[pos]==1&&tape[pos+1]==0&&tape[pos+2]==1&&tape[pos+3]==0&&tape[pos+4]==0){
        long i=pos+5; int ok=1;
        while(i+2<=hi){ if(tape[i]!=1||tape[i+1]!=0){ok=0;break;} i+=3; }
        if(ok&&i==hi+1&&tape[hi]==1){res=1;break;}
      }
    }
    printf("%s %lld ",res==1?"ev":res==2?"halt":"timeout",k);
    if(pos==lo)putchar('-'); for(long i=lo;i<pos;i++)putchar('0'+tape[i]); printf(" %c ",'A'+st); for(long i=pos;i<=hi;i++)putchar('0'+tape[i]); putchar('\n'); fflush(stdout);
    for(long i=lo-8;i<=hi+8;i++)tape[i]=0;
  }
}
