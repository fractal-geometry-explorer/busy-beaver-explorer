// turns MACHINE STEPS: at each new left/right extreme print side, step, state, head offset, raw tape lo..hi
#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); int maxp=atoi(v[3]);
 long long SZ=1<<22; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0,np=0; int lastside=-1;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  t[h]=m.w[q][y]; h+=m.d[q][y]; q=s; int ev=-1; if(h<lo){lo=h;ev=0;} if(h>hi){hi=h;ev=1;}
  if(ev>=0 && ev!=lastside){ lastside=ev; printf("%c %lld %c %lld ",ev?'R':'L',i+1,'A'+q,h-lo); for(long long p=lo;p<=hi;p++) putchar('0'+t[p]); putchar('\n'); if(++np>=maxp) return 0;}
  else if(ev>=0) lastside=ev; }
}
