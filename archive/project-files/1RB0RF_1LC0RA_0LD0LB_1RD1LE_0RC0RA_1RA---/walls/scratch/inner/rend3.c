/* For each long pass (from > 300 cells left) that turns at the right end: the state and the 24 cells behind the head
   when the pass entered the last K cells, and the last 60 cells at the turn. */
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long long N=atoll(argv[1]); long K=atol(argv[2]);
  int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, Q[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
  long Sz=1L<<26; unsigned char*t=calloc(Sz,1); long p=Sz/2,hi=p,mn=p; int q=0,last=1; int eq=-1; char ent[64];
  setvbuf(stdout,NULL,_IOFBF,1<<20);
  for(long long n=1;n<=N;n++){
    int b=t[p]; int d=D[q][b];
    if(d==1 && p==hi-K){ eq=q; for(int j=0;j<24;j++) ent[j]='0'+t[p-24+j]; ent[24]=0; }
    if(last==1 && d==-1 && p>=hi-3 && hi-mn>300 && eq>=0){
      printf("%lld %c %s ",n,"ABCDEF"[eq],ent); printf("%c ", "ABCDEF"[q]);
      for(long j=hi-60;j<=hi;j++) putchar('0'+t[j]); putchar('\n'); eq=-1; }
    if(last==1 && d==-1) mn=p;
    t[p]=W[q][b]; p+=d; if(p<mn)mn=p; q=Q[q][b]; last=d; if(p>hi)hi=p;
  }
  return 0;
}
