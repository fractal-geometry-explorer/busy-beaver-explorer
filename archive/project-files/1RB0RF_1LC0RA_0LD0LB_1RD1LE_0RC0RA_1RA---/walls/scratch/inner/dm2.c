#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, M[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, N[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
// args: pairs step,from ; prints tape from 'from' to the rightmost visited cell, with head marker
int main(int c,char**v){ long O=1L<<22; unsigned char*t=calloc(2*O,1); long h=O,mn=O,mx=O; int st=0; long s=0;
 for(int i=1;i+1<c;i+=2){long s1=atol(v[i]); long lo=atol(v[i+1]);
  while(s<s1){int b=t[h];t[h]=W[st][b];h+=M[st][b];st=N[st][b];s++; if(h<mn)mn=h; if(h>mx)mx=h;}
  printf("%ld %ld %c ",s,h-mn,"ABCDEF"[st]);
  for(long j=mn+lo;j<=mx+2;j++){ if(j==h) printf("%c>","ABCDEF"[st]); putchar('0'+t[j]);} printf("\n");}
}
