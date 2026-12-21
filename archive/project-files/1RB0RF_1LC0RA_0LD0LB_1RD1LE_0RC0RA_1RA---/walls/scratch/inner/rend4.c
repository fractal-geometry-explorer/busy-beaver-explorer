/* At each long-pass right-end turn: find the start of the last periodic block (scanning left from hi), and print
   the state with which this pass crossed that point, the 30 cells before it and the block length. */
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long long N=atoll(argv[1]);
  int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, Q[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
  long Sz=1L<<26; unsigned char*t=calloc(Sz,1); unsigned char*ls=calloc(Sz,1); long p=Sz/2,hi=p,mn=p; int q=0,last=1;
  setvbuf(stdout,NULL,_IOFBF,1<<20);
  for(long long n=1;n<=N;n++){
    int b=t[p]; int d=D[q][b];
    if(d==1) ls[p]=q;
    if(last==1 && d==-1 && p>=hi-3 && hi-mn>300){
      long e=hi; while(e>p-200 && t[e]==0) e--;           /* last 1 */
      long i=e-1; while(i>mn+2 && t[i]!=t[i-1] && t[i-1]!=t[i-2]) i--; /* back over alternation */
      printf("%lld %c %c %ld ",n,"ABCDEF"[ls[i]],"ABCDEF"[q],(e-i)/2);
      for(long j=i-30;j<=i+4;j++) putchar('0'+t[j]); printf(" ");
      for(long j=e-6;j<=e+1;j++) putchar('0'+t[j]); putchar('\n');
    }
    if(last==1 && d==-1) mn=p;
    t[p]=W[q][b]; p+=d; if(p<mn)mn=p; q=Q[q][b]; last=d; if(p>hi)hi=p;
  }
  return 0;
}
