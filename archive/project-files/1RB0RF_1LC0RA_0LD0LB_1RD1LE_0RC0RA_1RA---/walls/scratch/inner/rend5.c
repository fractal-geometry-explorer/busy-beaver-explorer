/* At each long-pass right-end turn: print step, the state the turn happens in, and the last 400 cells. */
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long long N=atoll(argv[1]), S0=atoll(argv[2]);
  int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, Q[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
  long Sz=1L<<26; unsigned char*t=calloc(Sz,1); long p=Sz/2,hi=p,mn=p; int q=0,last=1;
  setvbuf(stdout,NULL,_IOFBF,1<<20);
  for(long long n=1;n<=N;n++){
    int b=t[p]; int d=D[q][b];
    if(n>=S0 && last==1 && d==-1 && p>=hi-3 && hi-mn>300){
      printf("%lld %ld %c ",n,hi-mn,"ABCDEF"[q]); for(long j=hi-60;j<=hi;j++) putchar('0'+t[j]); putchar('\n'); }
    if(last==1 && d==-1) mn=p;
    t[p]=W[q][b]; p+=d; if(p<mn)mn=p; q=Q[q][b]; last=d; if(p>hi)hi=p;
  }
  return 0;
}
