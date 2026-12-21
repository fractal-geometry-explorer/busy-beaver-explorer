#include <stdio.h>
#include <stdlib.h>
#define TS 400000
unsigned char t[TS]; long stk_p[TS]; int stk_q[TS]; long stk_t[TS]; int sp=0;
int main(int c,char**v){long N=atol(v[1]);
 const char*m="1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE";int W[6][2],D[6][2],X[6][2];
 for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*q=m+7*s+3*b;W[s][b]=q[0]-'0';D[s][b]=q[1]=='R'?1:-1;X[s][b]=q[2]-'A';}
 long p=TS/2,lo=p,hi=p,last=p;int s=0; long K=0, nC=0;
 for(long i=0;i<N;i++){int b=t[p]; t[p]=W[s][b];p+=D[s][b];s=X[s][b];
  if(p<lo){lo=p;K++;} if(p>hi)hi=p;
  if(p==last+1){ if(s==2){nC++; if(nC<=40||nC%2000==0) printf("t=%ld C-entry at %ld from left, %ld from right, K=%ld\n",i,p-lo,hi-p,K);} }
  last=p;
 }
 printf("K=%ld nC=%ld\n",K,nC);
}
