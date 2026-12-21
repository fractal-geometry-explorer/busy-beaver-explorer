// for each right-move into cell p in state q, find the exit state when head first moves back to p-1. stack-based.
#include <stdio.h>
#include <stdlib.h>
#define TS 400000
unsigned char t[TS]; long stk_p[TS]; int stk_q[TS]; int sp=0;
long cnt[6][6];
int main(int c,char**v){long N=atol(v[1]);
 const char*m="1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE";int W[6][2],D[6][2],X[6][2];
 for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*q=m+7*s+3*b;W[s][b]=q[0]-'0';D[s][b]=q[1]=='R'?1:-1;X[s][b]=q[2]-'A';}
 long p=TS/2;int s=0;
 for(long i=0;i<N;i++){int b=t[p]; t[p]=W[s][b];p+=D[s][b];s=X[s][b];
  if(D[0][0]&&0){}
  if(p>0 && t[p]!=255){}
  // moved right into p: push
  // detect direction from last move
  static long last=TS/2; 
  if(p==last+1){stk_p[sp]=p;stk_q[sp]=s;sp++;}
  else { while(sp>0 && stk_p[sp-1]>p){ sp--; cnt[stk_q[sp]][s]++; } }
  last=p;
 }
 for(int a=0;a<6;a++){printf("enter %c:",'A'+a);for(int b=0;b<6;b++)printf(" %c=%ld",'A'+b,cnt[a][b]);puts("");}
}
