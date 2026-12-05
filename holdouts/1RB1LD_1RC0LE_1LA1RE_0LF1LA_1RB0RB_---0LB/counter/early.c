#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,1},{1,0},{1,1},{0,1},{1,0},{-1,0}};
int M[6][2]={{1,-1},{1,-1},{-1,1},{-1,-1},{1,1},{0,-1}};
int S[6][2]={{1,3},{2,4},{0,4},{5,0},{1,1},{-1,1}};
#define SZ 4000000
unsigned char t[SZ];
int main(int argc,char**argv){
  long long maxs=atoll(argv[1]);
  int p=SZ/2,s=0,mx=p,mn=p; long long tk=0; int lastN=0,lastb=0;
  for(long long n=0;n<maxs;n++){
    int r=t[p]; if(s==5&&r==0){printf("HALT\n");return 0;}
    t[p]=W[s][r]; p+=M[s][r]; s=S[s][r]; if(p<mn)mn=p; if(p>mx)mx=p;
    if(s==2&&t[p]==0&&p==mx&&t[p-1]==1){
      tk++; int b=p-1; while(t[b])b--; int N=p-1-b;
      if(N!=lastN+3 || b!=lastb){ printf("turn %lld step %lld: N %d -> %d, b %d -> %d, left end %d\n",tk,n+1,lastN,N,lastb-SZ/2,b-SZ/2,mn-SZ/2); }
      lastN=N; lastb=b;
    }
  }
}
