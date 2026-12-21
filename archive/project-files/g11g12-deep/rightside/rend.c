#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,1},{1,1},{1,0},{1,0},{0,1},{0,0}}, Mv[6][2]={{1,-1},{-1,1},{-1,-1},{-1,1},{1,1},{0,1}}, Nq[6][2]={{1,2},{0,3},{0,0},{3,4},{5,1},{-1,2}};
#define OFF 1000000
unsigned char T[2*OFF];
// print the right-end trajectory: each time the head is within K cells of the right end, the cell window and state
int main(int argc,char**argv){ long steps=atol(argv[1]); int K=atoi(argv[2]); long h=0; int q=0; long mn=0,mx=0; long lastprint=-100;
  for(long s=1;s<=steps;s++){ int r=T[h+OFF]; int nq=Nq[q][r]; if(nq<0){printf("HALT %ld\n",s);return 0;}
    if(h>=mx-K+1 && s>atol(argv[3])){ printf("%ld %c ", s, 'A'+q); for(long x=mx-30;x<=mx+2;x++){ putchar(x==h?'[':' '); putchar('0'+T[x+OFF]);} putchar('\n'); }
    T[h+OFF]=W[q][r]; h+=Mv[q][r]; q=nq; if(h>mx)mx=h; if(h<mn)mn=h; }
}
