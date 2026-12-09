/* b0.c: direct run; statistics of the events "B reads 0" (the only way into C, and C0 halts):
   the cells left of the head, and the distance to the left end of the visited tape.  usage: b0 MAXSTEPS */
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char t[N];
static const int W[6][2]={{1,0},{1,0},{0,1},{1,1},{1,0},{0,1}};
static const int Mv[6][2]={{1,1},{-1,-1},{0,-1},{-1,-1},{1,-1},{1,-1}};
static const int Nx[6][2]={{1,4},{2,4},{-1,3},{4,1},{0,5},{3,0}};
int main(int c,char**v){
  long long max=atoll(v[1]); long p=N/2,lo=p,hi=p; int s=0; long long i;
  long long pat[64]={0}; long long near[8]={0}; long long nb=0;
  for(i=0;i<max;i++){
    int b=t[p]; int ns=Nx[s][b];
    if(ns<0){printf("HALT %lld\n",i);return 0;}
    if(s==1&&b==0){ nb++; int k=t[p-1]|(t[p-2]<<1)|(t[p-3]<<2)|(t[p-4]<<3)|(t[p-5]<<4)|(t[p-6]<<5); pat[k]++; long d=p-lo; if(d<8)near[d]++; }
    t[p]=W[s][b]; p+=Mv[s][b]; s=ns; if(p<lo)lo=p; if(p>hi)hi=p;
  }
  printf("B0 events %lld\n",nb);
  for(int k=0;k<64;k++) if(pat[k]){ printf("left cells (nearest first) "); for(int j=0;j<6;j++) putchar('0'+((k>>j)&1)); printf(": %lld\n",pat[k]); }
  for(int d=0;d<8;d++) printf("at distance %d from left end: %lld\n",d,near[d]);
  return 0;
}
