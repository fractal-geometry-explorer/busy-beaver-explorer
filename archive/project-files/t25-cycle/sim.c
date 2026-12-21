// T25 simulator: dumps tape (as string) at chosen events.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char t[N];
// states A..F = 0..5 ; table[s][r] = write, move(+1/-1), next (-1 halt)
int W[6][2]={{1,0},{0,0},{1,0},{1,0},{1,1},{1,0}};
int M[6][2]={{1,0},{1,-1},{-1,1},{1,-1},{1,1},{-1,-1}};
int S[6][2]={{1,-1},{2,5},{3,4},{2,1},{3,0},{1,2}};
int main(int argc,char**argv){
  long long maxs=atoll(argv[1]); long long from=argc>2?atoll(argv[2]):0;
  int h=N/2,s=0,lo=h,hi=h;
  for(long long i=0;i<maxs;i++){
    if(i>=from && s==1 && t[h-1]==1&&t[h-2]==1&&t[h]==0&&t[h+1]==1){
      printf("%lld B ",i);
      for(int j=lo;j<h;j++)putchar('0'+t[j]); putchar('|'); for(int j=h;j<=hi;j++)putchar('0'+t[j]); putchar('\n');
    }
    int r=t[h]; if(S[s][r]<0){printf("HALT %lld\n",i);return 0;}
    t[h]=W[s][r]; h+=M[s][r]; s=S[s][r]; if(h<lo)lo=h; if(h>hi)hi=h;
  }
  return 0;
}
