// print RLE tape at left or right records. usage: rec MACHINE N side(L/R) every
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){char*m=v[1];long N=atol(v[2]);char side=v[3][0];long every=atol(v[4]);int W[6][2],M[6][2],S[6][2];
for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=m+7*i+3*b;W[i][b]=t[0]-'0';M[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]=='-'?-1:t[2]-'A';}
long L=1<<27;unsigned char*tp=calloc(L,1);long p=L/2,lo=p,hi=p;int s=0;long nrec=0,last=-every;
for(long n=0;n<N;n++){int b=tp[p];
 int ns=S[s][b];if(ns<0){printf("halt %ld\n",n);return 0;}tp[p]=W[s][b];p+=M[s][b];s=ns;
 int rec=0; if(p<lo){lo=p;if(side=='L')rec=1;} if(p>hi){hi=p;if(side=='R')rec=1;}
 if(rec && n-last>=every){ last=n; printf("%ld %c pos%+ld [%ld..%ld]:",n,'A'+s,p-L/2,lo-L/2,hi-L/2);
   long i=lo; while(i<=hi){int v=tp[i];long j=i;while(j<=hi&&tp[j]==v)j++; if(v) printf(" %ld",j-i); else printf(".%ld",j-i); i=j;} printf("\n"); fflush(stdout);} }
}
