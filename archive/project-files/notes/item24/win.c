#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<22)
unsigned char t[SZ];
int main(int argc,char**argv){
  long long a=atoll(argv[1]),b=atoll(argv[2]); long L=atol(argv[3]),R=atol(argv[4]); long p=SZ/2,o=p; int s=0;
  for(long long i=0;i<b;i++){
    int r=t[p];
    if(i>=a){ printf("%9lld %5ld ",i,p-o); for(long j=o+L;j<=o+R;j++){ if(j==p) printf("%c",(r?'A':'a')+s); else putchar('0'+t[j]); } putchar('\n'); }
    t[p]=W[s][r]; p+=M[s][r]; s=N[s][r];
  }
}
