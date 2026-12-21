// around MACHINE START COUNT: after START steps, print state + runs around head (6 each side) at each step where head reads 0
#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); long long S=atoll(v[2]); int C=atoi(v[3]);
 long long SZ=1<<24; unsigned char*t=calloc(SZ,1); long long h=SZ/2; int q=0; int np=0;
 for(long long i=0;;i++){int y=t[h]; if(i>=S && y==0){
   // runs left
   long long p=h-1; char buf[2000]; int k=0; char *outL[8]; long long L[8]; int bl[8]; int nl=0;
   while(nl<6){int b=t[p]; long long r=p; while(t[r]==b && h-r<100000) r--; L[nl]=p-r; bl[nl]=b; nl++; p=r; if(h-p>99999)break;}
   printf("%lld %c ",i,'A'+q); for(int j=nl-1;j>=0;j--) printf("%d^%lld ",bl[j],L[j]); printf("[0] ");
   p=h+1; for(int j=0;j<6;j++){int b=t[p]; long long r=p; while(t[r]==b && r-h<100000) r++; printf("%d^%lld ",b,r-p); p=r;} printf("\n");
   if(++np>=C) return 0;}
  int s=m.s[q][y]; if(s<0){printf("HALT\n");return 0;} t[h]=m.w[q][y]; h+=m.d[q][y]; q=s;}
}
