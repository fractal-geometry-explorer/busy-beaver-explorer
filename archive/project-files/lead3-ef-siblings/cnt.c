#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){char*m=v[1];long N=atol(v[2]);int W[6][2],M[6][2],S[6][2];
for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=m+7*i+3*b;W[i][b]=t[0]-'0';M[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]=='-'?-1:t[2]-'A';}
int L=1<<26;unsigned char*tp=calloc(L,1);long p=L/2;int s=0;long use[6][2]={0};
for(long n=0;n<N;n++){int b=tp[p];use[s][b]++;int ns=S[s][b];if(ns<0){printf("halt %ld\n",n);return 0;}tp[p]=W[s][b];p+=M[s][b];s=ns;if(p<0||p>=L){printf("oob\n");return 0;}}
for(int i=0;i<6;i++)printf("%c %ld %ld\n",'A'+i,use[i][0],use[i][1]);}
