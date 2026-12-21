// print tape at events: state s reading b. usage: ev MACHINE N S B maxprint
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){char*m=v[1];long N=atol(v[2]);int ES=v[3][0]-'A',EB=atoi(v[4]);long mp=atol(v[5]);int W[6][2],M[6][2],S[6][2];
for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=m+7*i+3*b;W[i][b]=t[0]-'0';M[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]=='-'?-1:t[2]-'A';}
long L=1<<24;unsigned char*tp=calloc(L,1);long p=L/2,lo=p,hi=p;int s=0;long np=0;
for(long n=0;n<N;n++){int b=tp[p];
 if(s==ES&&b==EB){ if(np++<mp){printf("%ld %c: ",n,'A'+s);
   for(long i=lo;i<=hi;i++){ if(i==p)printf("[%d]",tp[i]); else putchar('0'+tp[i]);} printf("\n");} }
 int ns=S[s][b];if(ns<0){printf("halt %ld\n",n);return 0;}tp[p]=W[s][b];p+=M[s][b];s=ns;if(p<lo)lo=p;if(p>hi)hi=p;}
printf("events %ld\n",np);}
