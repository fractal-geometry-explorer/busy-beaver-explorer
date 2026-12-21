#include <stdio.h>
#include <stdlib.h>
// generic: machine on argv[1]; reads step numbers on stdin (increasing); prints "t state pos leftblank tape-from-head"
#define N (1<<24)
unsigned char tape[N];
int W[6][2],Dd[6][2],Q[6][2];
int main(int argc,char**argv){
  const char*m=argv[1]; int dir=argc>2?atoi(argv[2]):1; // dir=1: print rightwards from head, -1 leftwards
  for(int s=0;s<6;s++)for(int y=0;y<2;y++){const char*c=m+7*s+3*y; if(c[2]=='-'){Q[s][y]=-1;continue;} W[s][y]=c[0]-'0';Dd[s][y]=c[1]=='R'?1:-1;Q[s][y]=c[2]-'A';}
  long long want,t=0; int p=N/2,q=argc>3?argv[3][0]-65:0,lo=p,hi=p;
  while(scanf("%lld",&want)==1){
    while(t<want){int y=tape[p]; int nq=Q[q][y]; if(nq<0){printf("HALT %lld\n",t);return 0;} tape[p]=W[q][y]; p+=Dd[q][y]; q=nq; t++; if(p<lo)lo=p; if(p>hi)hi=p; if(p<=1||p>=N-2){printf("OUT\n");return 1;}}
    int blank=1; if(dir==1){for(int i=lo;i<p;i++) if(tape[i]){blank=0;break;}} else {for(int i=p+1;i<=hi;i++) if(tape[i]){blank=0;break;}}
    printf("%lld %c %d %d ",t,'A'+q,p-N/2,blank);
    int last=p; if(dir==1){for(int i=p;i<=hi;i++) if(tape[i]) last=i; for(int i=p;i<=last;i++) putchar('0'+tape[i]);}
    else {for(int i=p;i>=lo;i--) if(tape[i]) last=i; for(int i=p;i>=last;i--) putchar('0'+tape[i]);}
    putchar('\n'); fflush(stdout);
  }
}
