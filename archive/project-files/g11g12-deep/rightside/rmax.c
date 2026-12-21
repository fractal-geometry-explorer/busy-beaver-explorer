#include <stdio.h>
#include <stdlib.h>
int W[6][2]={{1,1},{1,1},{1,0},{1,0},{0,1},{0,0}}, Mv[6][2]={{1,-1},{-1,1},{-1,-1},{-1,1},{1,1},{0,1}}, Nq[6][2]={{1,2},{0,3},{0,0},{3,4},{5,1},{-1,2}};
#define OFF 1000000
unsigned char T[2*OFF];
int main(int argc,char**argv){ long steps=atol(argv[1]); long h=0; int q=0; long mn=0,mx=0;
  for(long s=1;s<=steps;s++){ int r=T[h+OFF]; int nq=Nq[q][r]; if(nq<0){printf("HALT %ld\n",s);return 0;}
    T[h+OFF]=W[q][r]; h+=Mv[q][r]; q=nq;
    if(h>mx){mx=h; printf("R %ld %ld %ld\n",s,mx,mx-mn);} if(h<mn){mn=h;} }
}
