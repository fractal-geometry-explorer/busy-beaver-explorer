#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<22)
unsigned char t[SZ];
void pr(long a,long b){ long q=a; while(q<=b){ long k=0,z=q; while(z+1<=b&&t[z]==1&&t[z+1]==0){k++;z+=2;} if(k>=2){printf(" a%ld ",k);q=z;continue;} printf("%d",t[q]);q++; } }
int main(int argc,char**argv){
  long long a=atoll(argv[1]),b=atoll(argv[2]); long p=SZ/2,lo=p,hi=p; int s=0,ld=0;
  for(long long i=0;i<b;i++){
    int r=t[p]; int d=M[s][r];
    if(i>=a && d!=ld){ printf("%lld %c: ",i,'A'+s); pr(lo,p-1); printf(" [%c%d] ",'A'+s,r); pr(p+1,hi); printf("\n"); }
    ld=d; t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
