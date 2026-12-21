#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, M[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, N[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
int main(int c,char**v){long lo=atol(v[1]),hi=atol(v[2]);
 long O=1L<<22; unsigned char*t=calloc(2*O,1); long h=O,mn=O; int st=0; long s=0;
 for(int i=3;i<c;i++){long s1=atol(v[i]);
  while(s<s1){int b=t[h];t[h]=W[st][b];h+=M[st][b];st=N[st][b];s++; if(h<mn)mn=h;}
  printf("%ld %ld %c ",s,h-mn,"ABCDEF"[st]);
  for(long j=lo;j<hi;j++){ if(mn+j==h) printf("%c>","ABCDEF"[st]); putchar('0'+t[mn+j]);} printf("\n");}
}
