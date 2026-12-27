// dump tape (lo..hi-1 as 0/1 string) at chosen right records (state B), with time; args: T from every start left
//   start = 0..5: state the run starts in from blank tape (2 = C gives 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD, mirrored)
//   left = 1: only the first right record after each visit to the three cells at the left end
#include <stdio.h>
#include <stdlib.h>
#define N (1<<25)
static unsigned char tp[N];
static int W[6][2]={{1,0},{0,0},{1,1},{1,1},{0,1},{0,0}};
static int D[6][2]={{1,-1},{1,-1},{-1,-1},{1,-1},{0,1},{-1,1}};
static int NX[6][2]={{1,5},{2,2},{0,3},{4,2},{-1,0},{2,3}};
int main(int argc,char**argv){
  long long T=atoll(argv[1]); long long from=argc>2?atoll(argv[2]):0; long every=argc>3?atol(argv[3]):1;
  int s=argc>4?atoi(argv[4]):0, only=argc>5&&atoi(argv[5]), seen=0;
  long P0=N/2,p=P0,lo=p,hi=p; long long cnt=0;
  for(long long t=0;t<T;t++){
    int b=tp[p]; if(NX[s][b]<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=W[s][b]; p+=D[s][b]; s=NX[s][b];
    if(p<lo){lo=p;}
    if(p<lo+3)seen=1;
    if(p>hi){hi=p; if(s==1 && t>=from && (!only||seen) && (cnt++%every)==0){seen=0;printf("%lld %ld ",t+1,lo-P0); for(long i=lo;i<hi;i++)putchar('0'+tp[i]); putchar('\n');}}
  }
}
