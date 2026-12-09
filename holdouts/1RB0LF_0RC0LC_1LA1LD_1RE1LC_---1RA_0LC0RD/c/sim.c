// exploration simulator: prints compressed tape at record events
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char tp[N];
// state 0..5 = A..F ; table [s][b] = write, dir(+1/-1), next ; next=-1 halt
static int W[6][2]={{1,0},{0,0},{1,1},{1,1},{0,1},{0,0}};
static int D[6][2]={{1,-1},{1,-1},{-1,-1},{1,-1},{0,1},{-1,1}};
static int NX[6][2]={{1,5},{2,2},{0,3},{4,2},{-1,0},{2,3}};
static const char *words[7];
void comp(long lo,long hi,long p,int s){
  // greedy: at i, if tp[i..i+13] periodic with 7 and word is rotation of 0101111, extend
  long i=lo;
  while(i<=hi){
    long j=i;
    while(j+7<=hi && tp[j]==tp[j+7]) j++;
    long len=j-i+7; // periodic stretch [i, j+7)
    if(len>=21 && (p<i || p>=i+ (len/7)*7)){
      // check weight of word
      int w=0; for(int k=0;k<7;k++) w+=tp[i+k];
      if(w==5){ printf(" (");for(int k=0;k<7;k++)putchar('0'+tp[i+k]);printf(")^%ld",len/7); i+= (len/7)*7; continue;}
    }
    if(i==p) printf(" %c>", 'A'+s);
    else putchar(' ');
    putchar('0'+tp[i]); i++;
  }
  putchar('\n');
}
int main(int argc,char**argv){
  long long T=atoll(argv[1]); long long from=argc>2?atoll(argv[2]):0;
  int mode=argc>3?atoi(argv[3]):0; // 0: right records, 1: left records
  long p=N/2,lo=p,hi=p; int s=0;
  for(long long t=0;t<T;t++){
    int b=tp[p]; if(NX[s][b]<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=W[s][b]; p+=D[s][b]; s=NX[s][b];
    if(p<lo){lo=p; if(mode==1&&t>=from){printf("L t=%lld w=%ld:",t+1,hi-lo);comp(lo,hi,p,s);}}
    if(p>hi){hi=p; if(mode==0&&t>=from){printf("R t=%lld w=%ld:",t+1,hi-lo);comp(lo,hi,p,s);}}
  }
}
