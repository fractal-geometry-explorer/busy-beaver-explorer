// snaps: direct simulation from blank; print tape (cells lo..hi with head pos) at each step count given on argv (sorted)
#include <stdio.h>
#include <stdlib.h>
static const unsigned char W[6][2]={{1,1},{1,1},{1,1},{0,0},{1,0},{1,1}};
static const int Dd[6][2]={{1,1},{-1,-1},{1,-1},{-1,-1},{-1,1},{-1,0}};
static const int S[6][2]={{1,0},{2,4},{0,3},{1,2},{5,4},{1,-1}};
#define SZ (1<<16)
unsigned char tape[SZ];
int main(int argc,char**argv){
  long long h=SZ/2,lo=h,hi=h; int st=0; long long k=0;
  for(int a=1;a<argc;a++){
    long long tgt=atoll(argv[a]);
    while(k<tgt){
      int r=tape[h]; int ns=S[st][r]; if(ns<0){printf("HALT %lld\n",k+1);return 0;}
      tape[h]=W[st][r]; h+=Dd[st][r]; st=ns; k++;
      if(h<lo)lo=h; if(h>hi)hi=h;
    }
    printf("SNAP %lld st=%c head=%lld lo=%lld hi=%lld ",k,'A'+st,h-SZ/2,lo-SZ/2,hi-SZ/2);
    for(long long x=lo;x<=hi;x++) putchar('0'+tape[x]); putchar('\n'); fflush(stdout);
  }
}
