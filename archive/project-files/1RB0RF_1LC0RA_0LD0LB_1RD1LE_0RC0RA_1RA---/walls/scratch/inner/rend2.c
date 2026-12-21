/* At every right turn within 3 cells of the rightmost visited cell: print step, state, and the last 80 cells. */
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long long N=atoll(argv[1]); long long every=atoll(argv[2]);
  int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, Q[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
  long Sz=1L<<26; unsigned char*t=calloc(Sz,1); long p=Sz/2,hi=p; int q=0,last=1; long long cnt=0; long mn=p;
  setvbuf(stdout,NULL,_IOFBF,1<<20);
  for(long long n=1;n<=N;n++){
    int b=t[p]; int d=D[q][b];
    if(last==1 && d==-1 && p>=hi-3 && hi-mn>atol(argv[3])){ cnt++; if(cnt%every==0){ printf("%lld %d %ld ",n,q,hi-p); for(long j=hi-80;j<=hi;j++) putchar('0'+t[j]); putchar('\n'); } }
    if(last==1 && d==-1) mn=p; t[p]=W[q][b]; p+=d; if(p<mn)mn=p; q=Q[q][b]; last=d; if(p>hi)hi=p;
  }
  return 0;
}
