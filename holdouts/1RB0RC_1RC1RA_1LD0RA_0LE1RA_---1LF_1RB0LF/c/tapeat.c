// direct simulation to step N; print state and tape from the leftmost to the rightmost visited cell, head marked by |
#include <stdio.h>
#include <stdlib.h>
#define W (1<<24)
static unsigned char tp[W];
int main(int argc,char**argv){
  long long N=atoll(argv[1]);
  int wr[6][2]={{1,0},{1,1},{1,0},{0,1},{0,1},{1,0}};
  int mv[6][2]={{1,1},{1,1},{-1,1},{-1,1},{0,-1},{1,-1}};
  int nx[6][2]={{1,2},{2,0},{3,0},{4,0},{-1,5},{1,5}};
  long p=W/2+W/4, lo=p,hi=p; int s=0;
  for(long long t=0;t<N;t++){ int b=tp[p]; int n=nx[s][b]; if(n<0){printf("HALT %lld\n",t);return 0;}
    tp[p]=wr[s][b]; p+=mv[s][b]; s=n; if(p<lo)lo=p; if(p>hi)hi=p; }
  printf("%c ",'A'+s); for(long i=lo;i<=hi;i++){ if(i==p) putchar('|'); putchar('0'+tp[i]); } putchar('\n');
}
