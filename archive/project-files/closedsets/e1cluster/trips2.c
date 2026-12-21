#include "tm.h"
// for each trip between C-records print: hi_before, leftmost head pos in the trip (relative to lo), then the C-record tape
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 long long SZ=1LL<<26; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; long long mn=h;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT\n");return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s; if(h<lo)lo=h; if(h>hi)hi=h; if(h<mn)mn=h;
  if(ph==hi && h==hi-1 && q==2){ printf("%lld ",mn-lo); for(long long k=lo;k<=hi;k++) putchar('0'+t[k]); putchar('\n'); mn=h; } }}
