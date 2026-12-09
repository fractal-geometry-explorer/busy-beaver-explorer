// between right records: leftmost head position reached (relative to left end and right end)
#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char tp[N];
static int W[6][2]={{1,0},{0,0},{1,1},{1,1},{0,1},{0,0}};
static int D[6][2]={{1,-1},{1,-1},{-1,-1},{1,-1},{0,1},{-1,1}};
static int NX[6][2]={{1,5},{2,2},{0,3},{4,2},{-1,0},{2,3}};
int main(int argc,char**argv){
  long long T=atoll(argv[1]); long long from=argc>2?atoll(argv[2]):0;
  long p=N/2,lo=p,hi=p,mn=p; int s=0; long long last=0;
  for(long long t=0;t<T;t++){
    int b=tp[p]; if(NX[s][b]<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=W[s][b]; p+=D[s][b]; s=NX[s][b];
    if(p<mn) mn=p;
    if(p<lo){lo=p;}
    if(p>hi){hi=p; if(t>=from) printf("t=%lld dt=%lld width=%ld turnL_from_left=%ld depth=%ld st=%c\n",t+1,t+1-last,hi-lo,mn-lo,hi-mn,'A'+s); last=t+1; mn=p;}
  }
}
