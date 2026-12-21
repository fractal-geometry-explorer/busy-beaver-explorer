// rturns MACHINE STEPS: print the tape lo..hi each time the head turns left at the global right end; also mark left-end turns
#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 long long SZ=1<<22; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h<lo){lo=h; printf("L %lld\n",i);}
  if(h>hi) hi=h;
  else if(ph==hi && h<ph){ printf("R %lld %c %lld ",i,'A'+q,lo); for(long long p=lo;p<=hi;p++) putchar('0'+t[p]); putchar('\n'); }
 }}
