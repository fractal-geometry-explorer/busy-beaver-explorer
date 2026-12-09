// direct simulator: prints tape at left records (side L) or right records (R); args: steps every(print every k-th record) side
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<22)
static unsigned char tp[W];
int main(int argc,char**argv){
  long long N=atoll(argv[1]); int every=atoi(argv[2]); char side=argv[3][0];
  // A0 A1 B0 B1 ...: write, move(+1/-1), next
  int wr[6][2]={{1,0},{1,1},{1,0},{0,1},{0,1},{1,0}};
  int mv[6][2]={{1,1},{1,1},{-1,1},{-1,1},{0,-1},{1,-1}};
  int nx[6][2]={{1,2},{2,0},{3,0},{4,0},{-1,5},{1,5}};
  long p=W/2+W/4, lo=p, hi=p; int s=0; long long t; long cnt=0;
  for(t=0;t<N;t++){
    int b=tp[p]; int n=nx[s][b]; if(n<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=wr[s][b]; p+=mv[s][b]; s=n;
    int rec=0;
    if(p<lo){lo=p; if(side=='L') rec=1;}
    if(p>hi){hi=p; if(side=='R') rec=1;}
    if(rec){ cnt++; if(cnt%every==0){
      printf("%lld %c %ld %ld ",t+1,'A'+s,p-lo,hi-p);
      for(long i=lo;i<=hi;i++){ if(i==p) putchar('|'); putchar('0'+tp[i]); }
      putchar('\n'); }}
  }
  return 0;
}
