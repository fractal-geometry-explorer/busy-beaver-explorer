// raw sim of table T1 = 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE from start state S (0..5), blank tape.
// prints block list at sweep starts (state F at left gadget) every EVERY-th one, up to STEPS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1<<26)
static uint8_t t[N];
static void blocks(long a,long b){ // print cells a..b
  int k=0,run=0;
  for(long i=a;i<=b;i++){ if(t[i]){k++;continue;}
    if(k==3)run++; else { if(run){ if(run==1)putchar('.'); else printf("(%d)",run); run=0;}
      if(k<10)printf("%d",k); else printf("[%d]",k);} k=0;}
  if(run){ if(run==1)putchar('.'); else printf("(%d)",run);}
  if(k) printf("|%d",k);
}
int main(int c,char**v){
  int s=atoi(v[1]); long long steps=atoll(v[2]); long long every=atoll(v[3]); int width=c>4?atoi(v[4]):0;
  long p=N/2,lo=p,hi=p; long long ev=0;
  for(long long k=0;k<steps;k++){
    int x=t[p];
    if(s==5 && p-lo<=8 && t[p-1]==1){ int ok=1; for(long i=lo-1;i<p-1;i++) if(t[i]){ok=0;break;}
      if(ok){ if(every && ev%every==0){ long h=hi+1; while(h>p && !t[h]) h--; printf("%lld %lld %ld %ld ^",k,ev,p-lo,hi-p); if(width){blocks(p-1,h+1);} putchar('\n');} ev++; } }
    int nx=Nx[s][x]; if(nx<0){printf("HALT %lld\n",k);return 0;}
    t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p; if(p>hi)hi=p;
    if(p<10||p>N-10){printf("OOB\n");return 1;}
  }
  printf("END ev=%lld lo=%ld hi=%ld\n",ev,N/2-lo,hi-N/2);
}
