// dump tape (lo..hi-1 as 0/1 string) at chosen right records (state B), with time; args: T from every
#include <stdio.h>
#include <stdlib.h>
#define N (1<<25)
static unsigned char tp[N];
static int W[6][2]={{1,0},{0,0},{1,1},{1,1},{0,1},{0,0}};
static int D[6][2]={{1,-1},{1,-1},{-1,-1},{1,-1},{0,1},{-1,1}};
static int NX[6][2]={{1,5},{2,2},{0,3},{4,2},{-1,0},{2,3}};
int main(int argc,char**argv){
  long long T=atoll(argv[1]); long long from=argc>2?atoll(argv[2]):0; long every=argc>3?atol(argv[3]):1;
  long P0=N/2,p=P0,lo=p,hi=p; int s=0; long long cnt=0;
  for(long long t=0;t<T;t++){
    int b=tp[p]; if(NX[s][b]<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=W[s][b]; p+=D[s][b]; s=NX[s][b];
    if(p<lo){lo=p;}
    if(p>hi){hi=p; if(s==1 && t>=from && (cnt++%every)==0){printf("%lld %ld ",t+1,lo-P0); for(long i=lo;i<hi;i++)putchar('0'+tp[i]); putchar('\n');}}
  }
}
