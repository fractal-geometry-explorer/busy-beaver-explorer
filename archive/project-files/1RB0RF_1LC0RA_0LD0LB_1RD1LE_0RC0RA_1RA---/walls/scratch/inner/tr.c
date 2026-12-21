#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// A0 1RB A1 0RF B0 1LC B1 0RA C0 0LD C1 0LB D0 1RD D1 1LE E0 0RC E1 0RA F0 1RA
int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, M[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, N[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
int main(int c,char**v){long s0=atol(v[1]),s1=atol(v[2]);long lo=atol(v[3]),hi=atol(v[4]);int MIN=atoi(v[5]);
 long O=1L<<22; unsigned char*t=calloc(2*O,1); long h=O,mn=O; int st=0; long s=0;
 while(s<s0){int b=t[h];t[h]=W[st][b];h+=M[st][b];st=N[st][b];s++; if(h<mn)mn=h;}
 int last=1; long lastp=-1; char last_d=0;
 // print turns with |move| >= MIN, position relative to mn
 long seg_start=h; 
 while(s<s1){int b=t[h];int d=M[st][b];
  if(d!=last){ long p=h-mn; if(labs(p-seg_start)>=MIN){ printf("%ld %ld %c %c",s,p,"ABCDEF"[st],last==1?'R':'L');
      if(lo<hi){printf(" ");for(long i=lo;i<hi;i++)putchar('0'+t[mn+i]);} printf("\n");} seg_start=p; last=d;}
  t[h]=W[st][b];h+=d;st=N[st][b];s++; if(h<mn)mn=h;}
}
