#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); int K=atoi(v[3]);
 long long SZ=1<<22; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0; int cnt=0; long long show=-1; int dir=-1; long long ext=h,anchor=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  if(show>=0){ printf("%6lld %c ",i,'A'+q); for(long long p=h-16;p<=h+24;p++){ if(p==h) printf("[%d]",t[p]); else putchar('0'+t[p]);} printf("  pos=%lld hi=%lld lo=%lld\n",h-anchor,hi-anchor,lo-anchor); if(--show<0) return 0; }
  t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h>hi){hi=h; if(dir!=0){dir=0; ext=h; anchor=lo;}} if(h<lo){lo=h; if(dir!=1){dir=1;ext=h;}}
  if(dir==0 && h<ext){ ext=h; if(((h-anchor)&1)==1 && q==4 && t[h]==0 && t[h-1]==0 && h-lo>30){ if(++cnt==K) show=400; } }
 }}
