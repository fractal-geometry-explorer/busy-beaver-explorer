#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<22)
unsigned char t[SZ];
void pr(long a,long b){ long q=a; while(q<=b){ long k=0,z=q; while(z+1<=b&&t[z]==1&&t[z+1]==0){k++;z+=2;} if(k>=1){printf(" (10)^%ld ",k);q=z;continue;} printf("%d",t[q]);q++; } }
int main(int argc,char**argv){
  long long a=atoll(argv[1]),b=atoll(argv[2]); long p=SZ/2,lo=p,hi=p; int s=0; int cnt=0,maxc=atoi(argv[3]);
  for(long long i=0;i<b;i++){
    int r=t[p];
    // marker bounce: A on 0, next 0, next 1, prev 1? window 0 1 0 [A0] 0 1
    if(i>=a && s==0 && r==0 && t[p+1]==0 && t[p+2]==1){ printf("%lld: ",i); pr(lo,p-1); printf(" [A] "); pr(p,hi); printf("\n"); if(++cnt>=maxc) return 0; }
    t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
