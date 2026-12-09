/* arr.c: direct run; each time the head steps left from cell lo+K+1 to lo+K (lo = leftmost visited cell), print the
   state and the cells lo..lo+W-1 (distinct lines only via sort|uniq -c).  usage: arr MAXSTEPS K W */
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char t[N];
static const int Wr[6][2]={{1,0},{1,0},{0,1},{1,1},{1,0},{0,1}};
static const int Mv[6][2]={{1,1},{-1,-1},{0,-1},{-1,-1},{1,-1},{1,-1}};
static const int Nx[6][2]={{1,4},{2,4},{-1,3},{4,1},{0,5},{3,0}};
int main(int c,char**v){
  long long max=atoll(v[1]); int K=atoi(v[2]), W=atoi(v[3]); long p=N/2,lo=p,hi=p; int s=0; long long i;
  for(i=0;i<max;i++){
    int b=t[p]; int ns=Nx[s][b];
    if(ns<0){printf("HALT %lld\n",i);return 0;}
    long np=p+Mv[s][b];
    if(np==lo+K && p==lo+K+1){ putchar('A'+ns); putchar(' '); for(long q=lo;q<lo+W;q++){ if(q==np)putchar('|'); putchar('0'+(q==p?Wr[s][b]:t[q]));} putchar('\n'); }
    t[p]=Wr[s][b]; p=np; s=ns; if(p<lo)lo=p; if(p>hi)hi=p;
  }
  return 0;
}
