#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  const char*M=argv[1]; long long S=atoll(argv[2]),E=atoll(argv[3]),K=atoll(argv[4]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3; if(p[0]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
  int N=1<<24; unsigned char*t=calloc(N,1); long long pos=N/2,lo=pos,hi=pos; int st=0; long long k=0;
  while(k<E){
    int r=t[pos]; if(ns[st][r]<0){printf("HALT %lld\n",k);return 0;}
    t[pos]=nw[st][r]; pos+=mv[st][r]; st=ns[st][r]; k++;
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(k>=S && (k-S)%K==0){
      printf("%lld %c %lld ",k,'A'+st,pos-lo);
      for(long long j=lo;j<=hi;j++)putchar('0'+t[j]); putchar('\n');
    }
  }
}
