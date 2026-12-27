// tapeat M T : prints the tape (stripped of outer zeros), head position in it and the state after T steps from blank
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){const char*m=v[1];long long T=atof(v[2]);int W[6][2],D[6][2],N[6][2];
 for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=m+s*7+b*3;if(t[0]=='-'){N[s][b]=-1;continue;}W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;N[s][b]=t[2]-'A';}
 long long SZ=1LL<<28;char*tp=calloc(SZ,1);long long p=SZ/2,lo=p,hi=p;int s=0;
 for(long long n=0;n<T;n++){int b=tp[p];if(N[s][b]<0){printf("HALT %lld\n",n);return 0;}tp[p]=W[s][b];p+=D[s][b];s=N[s][b];if(p<lo)lo=p;if(p>hi)hi=p;}
 while(lo<hi&&!tp[lo])lo++;while(hi>lo&&!tp[hi])hi--;
 for(long long i=lo;i<=hi;i++)putchar('0'+tp[i]);printf(" %lld %c\n",p-lo,'A'+s);}
