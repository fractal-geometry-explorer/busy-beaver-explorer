// u_k: one period of the signal stream that leaves k zero bits fed one F per tick (see README.md).
// usage: uk KMAX CAP   prints k, m(k) (the period is 2^m(k) ticks) and |u_k|.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// symbols: 0=A 1=D 2=F
int main(int argc,char**argv){ int K=atoi(argv[1]); size_t cap=(size_t)atoll(argv[2]);
 unsigned char*u=malloc(cap),*v=malloc(cap); size_t n=1; u[0]=2; int m=0;
 for(int k=1;k<=K;k++){ size_t nf=0; for(size_t i=0;i<n;i++) nf+=(u[i]==2);
  int reps=(nf&1)?2:1; if(reps==2)m++; size_t o=0; int s=0;
  for(int r=0;r<reps;r++) for(size_t i=0;i<n;i++){ unsigned char c=u[i];
    if(!s){ if(c==2){v[o++]=0;s=1;} else if(c==1){v[o++]=2;} }
    else { if(c==2){v[o++]=2;s=0;} else v[o++]= c==0?1:0; }
    if(o>=cap){printf("cap at k=%d\n",k);return 0;} }
  unsigned char*t=u;u=v;v=t;n=o; printf("%d m %d len %zu\n",k,m,n); fflush(stdout);
 }
}
