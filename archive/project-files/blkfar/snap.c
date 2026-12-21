// snap MACHINE STEPS NSNAP : prints NSNAP snapshots (evenly spaced) "pos tape" with tape as 0/1 string
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){const char*M=v[1];long long N=atoll(v[2]);int ns=atoi(v[3]);
int W=1<<22;unsigned char*t=calloc(W,1);long long h=W/2,lo=h,hi=h;int s=0;int nst=(strlen(M)+1)/7;
int wr[8][2],mv[8][2],nx[8][2];for(int q=0;q<nst;q++)for(int b=0;b<2;b++){const char*x=M+7*q+3*b;
 if(x[0]=='-'||x[2]=='-'){nx[q][b]=-1;continue;}wr[q][b]=x[0]-'0';mv[q][b]=x[1]=='R'?1:-1;nx[q][b]=x[2]-'A';}
for(long long i=1;i<=N;i++){int b=t[h];if(nx[s][b]<0){printf("HALT %lld\n",i);return 0;}t[h]=wr[s][b];h+=mv[s][b];s=nx[s][b];
 if(h<1||h>=W-1){printf("OUT\n");return 0;} if(h<lo)lo=h;if(h>hi)hi=h;
 if(i%(N/ns)==0){printf("%lld %c ",h-lo,'A'+s);for(long long j=lo;j<=hi;j++)putchar('0'+t[j]);putchar('\n');}}
return 0;}
