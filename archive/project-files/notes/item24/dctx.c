#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<22)
unsigned char t[SZ];
int main(int argc,char**argv){
  long long n=atoll(argv[1]); long p=SZ/2,lo=p,hi=p; int s=0; int L=atoi(argv[2]),R=atoi(argv[3]);
  for(long long i=0;i<n;i++){
    int r=t[p];
    if(s==2&&r==1){ for(long j=p-L;j<=p+R;j++){ if(j==p) putchar('['); putchar(j<lo||j>hi?'_':'0'+t[j]); if(j==p) putchar(']');} putchar('\n'); }
    if(N[s][r]<0){printf("HALT %lld\n",i);return 0;}
    t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
