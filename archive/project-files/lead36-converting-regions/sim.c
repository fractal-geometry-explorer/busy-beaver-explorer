// simulate machine, at each time head at left end of visited region print block-length sequence
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  const char*M=argv[1]; long long maxs=atoll(argv[2]); int side=argv[3][0]=='R'; int every=argc>4?atoi(argv[4]):1;
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3; if(p[0]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
  int N=1<<24; unsigned char*t=calloc(N,1); long long pos=N/2,lo=pos,hi=pos; int st=0; long long k=0,cnt=0;
  while(k<maxs){
    int r=t[pos]; if(ns[st][r]<0){printf("HALT %lld\n",k);return 0;}
    t[pos]=nw[st][r]; pos+=mv[st][r]; st=ns[st][r]; k++;
    int newc=0; if(pos<lo){lo=pos;newc=1;} if(pos>hi){hi=pos;newc=1;}
    if(newc && ((side==0&&pos==lo)||(side==1&&pos==hi))){ cnt++; if(cnt%every) continue;
      printf("%lld %c ",k,'A'+st);
      // blocks
      long long i=lo+ (side==0?1:0); int run=0; long long e=hi;
      // print run-length of 1-blocks separated by zeros; zeros of length>1 shown as z<len>
      long long j=lo; 
      while(j<=hi){ if(j==pos){printf("|");} if(t[j]){run++;} else { if(run){printf("%d ",run);run=0;} else printf("0 ");} j++;}
      if(run)printf("%d",run); printf("\n");
    }
  }
}
