// at right records in state B: print gaps between maximal period-7 stretches; stretch shown as [len]
#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char tp[N];
static int W[6][2]={{1,0},{0,0},{1,1},{1,1},{0,1},{0,0}};
static int D[6][2]={{1,-1},{1,-1},{-1,-1},{1,-1},{0,1},{-1,1}};
static int NX[6][2]={{1,5},{2,2},{0,3},{4,2},{-1,0},{2,3}};
void comp(long lo,long hi){
  long i=lo;
  while(i<=hi){
    long j=i; while(j+7<=hi && tp[j]==tp[j+7]) j++;
    long len=j-i+7;
    if(j-i>=14){ printf(" [%ld]",len); i=i+len; if(i>hi+1) i=hi+1; }
    else { putchar(' '); putchar('0'+tp[i]); i++; }
  }
  putchar('\n');
}
int main(int argc,char**argv){
  long long T=atoll(argv[1]); long long from=argc>2?atoll(argv[2]):0; int every=argc>3?atoi(argv[3]):1;
  long p=N/2,lo=p,hi=p,mn=p; int s=0; long long cnt=0;
  for(long long t=0;t<T;t++){
    int b=tp[p]; if(NX[s][b]<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=W[s][b]; p+=D[s][b]; s=NX[s][b];
    if(p<mn) mn=p;
    if(p<lo){lo=p;}
    if(p>hi){hi=p; if(s==1){ if(t>=from && (cnt++%every)==0){printf("t=%lld d=%ld:",t+1,hi-mn);comp(lo,hi-1);} mn=p;}}
  }
}
