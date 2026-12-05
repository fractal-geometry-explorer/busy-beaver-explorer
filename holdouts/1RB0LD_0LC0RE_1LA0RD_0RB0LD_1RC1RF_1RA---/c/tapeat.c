#include <stdio.h>
#include <stdlib.h>
#define N (1<<20)
unsigned char tape[N];
int main(int argc,char**argv){
  const char*m="1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---";
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; ns[s][r]=p[2]-'A';}
  long pos=N/2,lo=pos,hi=pos; int st=0; long long t=0; int k=1;
  long long e1=0;
  while(k<argc){ long long target=atoll(argv[k++]);
    while(t<target){int r=tape[pos]; if(st==4&&r==1)e1++; int s2=ns[st][r]; if(s2<0){printf("HALT %lld\n",t);return 0;}
      tape[pos]=nw[st][r]; pos+=mv[st][r]; st=s2; t++; if(pos<lo)lo=pos; if(pos>hi)hi=pos;}
    long a=lo,b=hi; while(a<pos&&!tape[a])a++; while(b>pos&&!tape[b])b--;
    printf("%lld %ld %ld %c %lld ",t,a-N/2,pos-N/2,'A'+st,e1); for(long i=a;i<=b;i++)putchar('0'+tape[i]); putchar('\n'); fflush(stdout);}
}
