// direct sim of G; at each new left-end record (head reaches new lo) after step >= start, dump tape (tokens raw bits)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  long long N=atof(argv[1]); long long start=atof(argv[2]); long long every=atof(argv[3]);
  long long SZ=1LL<<28; unsigned char*t=calloc(SZ,1); long long p=SZ/2,lo=p,hi=p; int q=0;
  // states A..E = 0..4 ; table [q][c] = write,move,next
  int W[5][2]={{1,1},{1,0},{1,1},{1,0},{0,1}}; int M[5][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,-1}};
  int Q[5][2]={{1,0},{2,3},{3,1},{0,4},{1,4}};
  long long nextdump=start;
  for(long long n=0;n<N;n++){
    int c=t[p];
    if(q==3&&c==0&&t[p-1]==1){printf("HALT %lld\n",n);return 0;}
    t[p]=W[q][c]; p+=M[q][c]; q=Q[q][c];
    if(p<lo){lo=p; if(n>=nextdump){ nextdump=n+every;
       printf("STEP %lld lo %lld hi %lld\n",n,lo-SZ/2,hi-SZ/2);
       for(long long i=lo;i<=hi;i++)putchar('0'+t[i]); putchar('\n'); fflush(stdout);} }
    if(p>hi)hi=p;
  }
  return 0;
}
