/* snap.c: print the tape with head marker at steps FROM, FROM+EVERY, ... TO.  usage: snap FROM TO EVERY */
#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char t[N];
static const int W[6][2]={{1,0},{1,0},{0,1},{1,1},{1,0},{0,1}};
static const int Mv[6][2]={{1,1},{-1,-1},{0,-1},{-1,-1},{1,-1},{1,-1}};
static const int Nx[6][2]={{1,4},{2,4},{-1,3},{4,1},{0,5},{3,0}};
int main(int c,char**v){
  long long from=atoll(v[1]),to=atoll(v[2]),every=atoll(v[3]);
  long p=N/2,lo=p,hi=p; int s=0; long long i;
  for(i=0;i<=to;i++){
    if(i>=from && (i-from)%every==0){ printf("%lld %ld %c ",i,p-lo,'A'+s); for(long q=lo;q<=hi;q++){ if(q==p)putchar('|'); putchar('0'+t[q]);} putchar('\n'); }
    int b=t[p]; int ns=Nx[s][b];
    if(ns<0){printf("HALT %lld\n",i);return 0;}
    t[p]=W[s][b]; p+=Mv[s][b]; s=ns; if(p<lo)lo=p; if(p>hi)hi=p;
  }
  return 0;
}
