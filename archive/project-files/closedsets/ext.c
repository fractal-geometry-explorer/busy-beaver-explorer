// ext MACHINE STEPS: print RLE tape at each new-extreme event (side, state, step), limited count
#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long N=atoll(v[2]); int maxp=c>3?atoi(v[3]):60;
 long long SZ=1<<22; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0,np=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=m.s[q][y]; if(s<0){printf("HALT %lld\n",i);return 0;}
  t[h]=m.w[q][y]; h+=m.d[q][y]; q=s; int ev=0; if(h<lo){lo=h;ev=1;} if(h>hi){hi=h;ev=2;}
  if(ev && (i%1==0)){ static long long last=0; if(i-last< (N/ (maxp*4))) continue; last=i;
   printf("%lld %c%c: ",i+1,ev==1?'L':'R','A'+q);
   long long p=lo; while(p<=hi){int b=t[p];long long r=p; while(r<=hi&&t[r]==b&&r!=h)r++; if(p==h){printf("[%c]%d ",'A'+q,b);p++;continue;} printf("%d^%lld ",b,r-p);p=r;} printf("\n"); if(++np>=maxp)return 0;}}
}
