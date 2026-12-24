// resync M MAXSTEPS < "L S R": run the machine from a configuration (head on first cell of R, state S) until
// the head has just moved left in state A and everything to its right is 1010 (1110|1111)* 111 01010 up to the right end
// of the visited tape. Prints "sync steps LEFT RIGHT" (LEFT ends with the cell under the head), "halt steps tape" or "timeout steps".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char tape[N]; static char L[N/4],R[N/4],SS[8];
static int form(long p,long hi){ // cells p..hi
  long len=hi-p+1; if(len<12 || (len%4)!=0) return 0;
  if(!(tape[p]==1&&tape[p+1]==0&&tape[p+2]==1&&tape[p+3]==0)) return 0;
  long q=p+4; long e=hi-7; // groups until e, then 111 01010
  for(;q<e;q+=4){ if(!(tape[q]&&tape[q+1]&&tape[q+2])) return 0; }
  if(q!=e) return 0;
  return tape[e]&&tape[e+1]&&tape[e+2]&&!tape[e+3]&&tape[e+4]&&!tape[e+5]&&tape[e+6]&&!tape[e+7];
}
int main(int c,char**v){
  int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*t=v[1]+7*i+3*b; if(t[0]=='-'){S[i][b]=-1;continue;} W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]-'A';}
  long long max=atoll(v[2]);
  while(scanf("%s %s %s",L,SS,R)==3){
    memset(tape,0,N); long pos=N/2; long nl=strcmp(L,"-")?strlen(L):0, nr=strcmp(R,"-")?strlen(R):0;
    for(long i=0;i<nl;i++)tape[pos-nl+i]=L[i]-'0'; for(long i=0;i<nr;i++)tape[pos+i]=R[i]-'0';
    long lo=pos-nl,hi=pos+nr-1; int st=SS[0]-'A'; long long k=0; int res=0;
    while(k<max){
      if(pos>hi)hi=pos; if(pos<lo)lo=pos;
      int b=tape[pos]; if(S[st][b]<0){res=2;break;}
      int d=D[st][b]; tape[pos]=W[st][b]; pos+=d; st=S[st][b]; k++;
      if(st==0 && d<0 && tape[pos+1]==1 && tape[pos+2]==0 && form(pos+1,hi)){res=1;break;}
    }
    if(res==1){ if(pos<lo)lo=pos; printf("sync %lld ",k); for(long i=lo;i<=pos;i++)putchar('0'+tape[i]); putchar(' '); for(long i=pos+1;i<=hi;i++)putchar('0'+tape[i]); putchar('\n'); }
    else if(res==2){ printf("halt %lld ",k+1); for(long i=lo;i<=hi;i++)putchar('0'+tape[i]); printf(" %c %ld\n",'A'+st,pos-lo); }
    else printf("timeout %lld\n",k);
    fflush(stdout);
  }
}
