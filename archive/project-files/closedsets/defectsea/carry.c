// carry MACHINE STEPS W SIDE(0: leftward sweeps, 1: rightward): during each sweep, at each first arrival at a new pair
// (aligned to the far end where the sweep ends... we align to the end the sweep started from) print q, input pair, window
#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); int W=atoi(v[3]); int SIDE=atoi(v[4]);
 long long SZ=1<<22; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; int dir=-1; long long ext=h; long long anchor=0; long long trip=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h>hi){hi=h; if(dir!=0){dir=0; ext=h; anchor=lo; trip++; printf("T %lld R\n",trip);} }
  if(h<lo){lo=h; if(dir!=1){dir=1; ext=h; anchor=hi; trip++; printf("T %lld L\n",trip);} }
  if(SIDE==0 && dir==0 && h<ext){ ext=h; if(((h-anchor)&1)==1){ // h is right cell of pair (h-1,h)
      printf("%c %d%d ",'A'+q,t[h-1],t[h]); for(int k=1;k<=W;k++) putchar('0'+t[h+k]); putchar('\n'); } }
  if(SIDE==1 && dir==1 && h>ext){ ext=h; if(((anchor-h)&1)==1){ // h is left cell of pair (h,h+1)
      printf("%c %d%d ",'A'+q,t[h],t[h+1]); for(int k=1;k<=W;k++) putchar('0'+t[h-k]); putchar('\n'); } }
 }}
