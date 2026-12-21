#include "tm.h"
// at each step where head moves left from hi: print step state lo-relative length and tape lo..hi
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 long long SZ=1LL<<26; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s; if(h<lo)lo=h; if(h>hi)hi=h;
  if(ph==hi && h==hi-1){ printf("%lld %c ",i,'A'+q); for(long long k=lo;k<=hi;k++) putchar('0'+t[k]); putchar('\n');} }}
