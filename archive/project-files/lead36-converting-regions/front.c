#include <stdio.h>
#include <stdlib.h>
// after step S, track max head position reached after the head first comes within 300 cells of left end; print when it increases
int main(int argc,char**argv){
  const char*M=argv[1]; long long S=atoll(argv[2]),E=atoll(argv[3]); int every=atoi(argv[4]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3; if(p[0]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
  int N=1<<24; unsigned char*t=calloc(N,1); long long pos=N/2,lo=pos,hi=pos; int st=0; long long k=0;
  int armed=0; long long mx=0; long long cnt=0;
  while(k<E){
    int r=t[pos]; if(ns[st][r]<0){printf("HALT %lld\n",k);return 0;}
    t[pos]=nw[st][r]; pos+=mv[st][r]; st=ns[st][r]; k++;
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(k<S) continue;
    if(!armed){ if(pos-lo<300){armed=1;mx=pos;} continue;}
    if(pos>mx){ mx=pos; cnt++; if(cnt%every==0){
      printf("%lld %c %lld ",k,'A'+st,pos-lo);
      long long e=pos+200; if(e>hi)e=hi;
      for(long long j=lo;j<=e;j++)putchar('0'+t[j]); putchar('\n');}
    }
  }
}
