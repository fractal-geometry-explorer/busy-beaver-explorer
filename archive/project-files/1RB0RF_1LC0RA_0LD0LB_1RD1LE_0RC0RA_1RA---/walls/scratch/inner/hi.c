#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, M[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, N[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
int main(int c,char**v){ long O=1L<<22; unsigned char*t=calloc(2*O,1); long h=O,mn=O,mx=O; int st=0; long s=0;
 for(int i=1;i<c;i++){long s1=atol(v[i]);
  while(s<s1){int b=t[h];t[h]=W[st][b];h+=M[st][b];st=N[st][b];s++; if(h<mn)mn=h; if(h>mx)mx=h;}
  printf("%ld hi %ld\n",s,mx-mn);}
}
