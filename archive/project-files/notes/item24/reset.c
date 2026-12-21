#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
#define SZ (1<<22)
unsigned char t[SZ];
void prw(long lo,long hi,long p){
  long i=lo;
  while(i<=hi){
    if(i==p){printf("[B]");i++;continue;}
    long k=0,z=i; while(z+1<=hi && z!=p&&z+1!=p && t[z]==1&&t[z+1]==0){k++;z+=2;}
    if(k>=2){printf(" a%ld ",k);i=z;continue;}
    printf("%d",t[i]);i++;
  }
}
int main(int argc,char**argv){
  long long n=atoll(argv[1]); long p=SZ/2,lo=p,hi=p; int s=0; int prev_small=0; long long cnt=0;
  for(long long i=0;i<n;i++){
    int r=t[p];
    if(s==1&&r==0&&t[p-1]==1&&t[p-2]==0&&(t[p+1]==1||p==hi)){
      long q=p-1,x=0; while(t[q-1]==0&&t[q-2]==1){q-=2;x++;}
      if(prev_small || p==hi){ printf("%lld x=%ld: ",i,x); prw(lo,hi,p); printf("\n"); if(p==hi) printf("\n"); }
      prev_small = (x<=0);
    }
    if(N[s][r]<0){printf("HALT %lld\n",i);return 0;}
    t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
}
