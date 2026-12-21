#include "tm.h"
// dt2: at each D-turn print step, ncells, pairs aligned from the RIGHT end (leftover cell first, as digit)
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]);
 long long SZ=1LL<<26; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h; t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;
  if(h<lo)lo=h; if(h>hi)hi=h;
  else if(ph==hi && h<ph && q==3){ long long len=hi-lo+1; printf("%lld %lld ",i+1,len); long long p=lo; for(p=lo;p<=hi;p++)putchar(48+t[p]); putchar(10); continue;
     if(len%2){putchar('0'+t[lo]);p++;} else putchar('_');
     for(;p+1<=hi;p+=2){int a=t[p],b=t[p+1]; putchar(a? (b?'J':'.') : (b?'o':'D'));} putchar('\n'); } }
}
