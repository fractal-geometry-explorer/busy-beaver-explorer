/* At each long-pass right-end turn print step, and a hash of the last W cells (state included). */
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long long N=atoll(argv[1]); long Wd=atol(argv[2]);
  int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, Q[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
  long Sz=1L<<26; unsigned char*t=calloc(Sz,1); long p=Sz/2,hi=p,mn=p,lo=p; int q=0,last=1;
  setvbuf(stdout,NULL,_IOFBF,1<<20);
  for(long long n=1;n<=N;n++){
    int b=t[p]; int d=D[q][b];
    if(last==1 && d==-1 && p>=hi-3 && hi-mn>300){
      unsigned long long h=1469598103934665603ULL^q; for(long j=hi-Wd;j<=hi;j++){h^=t[j]; h*=1099511628211ULL;}
      h^=(hi-p); printf("%lld %ld %ld %016llx\n",n,hi-mn,hi-lo,h); }
    if(last==1 && d==-1) mn=p;
    t[p]=W[q][b]; p+=d; if(p<mn)mn=p; if(p<lo)lo=p; q=Q[q][b]; last=d; if(p>hi)hi=p;
  }
  return 0;
}
