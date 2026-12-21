#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); long long S[200]; long A[200],Bq[200]; setvbuf(stdout,NULL,_IOFBF,1<<20); int K=0;
  while(fscanf(f,"%lld %ld %ld",&S[K],&A[K],&Bq[K])==3)K++;
  int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, Q[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
  long Sz=1L<<26; unsigned char*t=calloc(Sz,1); long p=Sz/2,lo=p; int q=0; int k=0;
  for(long long n=1;k<K;n++){
    int b=t[p];
    while(k<K && n==S[k]){ /* same convention as anchors.c: state before step n */
      printf("%lld %d ",n,q);
      long a=lo+A[k], e=lo+Bq[k]; if(a<lo)a=lo;
      for(long j=a;j<=e;j++){ if(j==p) putchar('|'); putchar('0'+t[j]); }
      putchar('\n'); k++;
    }
    t[p]=W[q][b]; p+=D[q][b]; q=Q[q][b];
    if(p<lo)lo=p;
  }
  return 0;
}
