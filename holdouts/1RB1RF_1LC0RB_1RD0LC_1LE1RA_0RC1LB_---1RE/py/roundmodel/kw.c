#include <stdio.h>
#include <stdlib.h>
#define TS 4000000
unsigned char t[TS];
int main(int c,char**v){long N=atol(v[1]);
 const char*m="1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE";int W[6][2],D[6][2],X[6][2],H[6][2]={0};
 for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*q=m+7*s+3*b;if(q[2]=='-'){H[s][b]=1;continue;}W[s][b]=q[0]-'0';D[s][b]=q[1]=='R'?1:-1;X[s][b]=q[2]-'A';}
 long p=TS/2,lo=p,hi=p;int s=0;long K=0;
 for(long i=0;i<N;i++){int b=t[p]; if(H[s][b]){printf("HALT %ld\n",i);return 0;} t[p]=W[s][b];p+=D[s][b];s=X[s][b];
  if(p>hi)hi=p;
  if(p<lo){lo=p;K++; if(K%3==0){ if(s!=2||t[p]!=0) printf("odd K\n"); printf("%ld ",i); for(long k=p+1;k<=hi;k++)putchar('0'+t[k]); putchar('\n');}}
 }}
