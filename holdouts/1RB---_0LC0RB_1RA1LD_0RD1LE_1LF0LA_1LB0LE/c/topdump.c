// topdump M STEPS VS: at each top-level visit start, print step, q, and tape read from hi down to lo (mirrored), '|' before q
#include <stdio.h>
#include <stdlib.h>
#define N (1<<22)
static unsigned char tape[N]; static long stk[1<<20];
int main(int argc,char**argv){char*m=argv[1];int nw[6][2],mv[6][2],ns[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*p=m+s*7+r*3; if(p[2]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
 int VS=argv[3][0]-'A'; long long T=atoll(argv[2]); long pos=N/2,lo=pos,hi=pos; int st=0; int sp=0;
 for(long long t=1;t<=T;t++){int r=tape[pos];int s2=ns[st][r]; if(s2<0){printf("HALT %lld\n",t);return 0;}
  tape[pos]=nw[st][r]; pos+=mv[st][r]; st=s2; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
  while(sp>0 && pos==stk[sp-1]+1) sp--;
  if(st==VS){ if(sp==0){ printf("%lld q=%ld hi=%ld ",t,pos-N/2,hi-N/2); for(long i=hi;i>=lo;i--){ if(i==pos)putchar('|'); putchar('0'+tape[i]);} putchar('\n'); fflush(stdout);} stk[sp++]=pos;}
 }}
