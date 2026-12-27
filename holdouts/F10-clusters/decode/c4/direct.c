// direct run: at every left-edge visit in state E print "visit steps hash" (hash of the tape right of the edge cell, trailing zeros stripped)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define N (1<<26)
static unsigned char tape[N];
int main(int c,char**v){const char*m="1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC";double maxs=atof(v[1]);
 int W[6][2],Mv[6][2],S[6][2];
 for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
  if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
 long p=N/2,lo=p,hi=p;int q=0;unsigned long long t=0;int lastd=0;
 while(t<maxs){int b=tape[p];
  if(p==lo&&q==4&&lastd==-1){long e=hi;while(e>p&&!tape[e])e--;uint64_t h=1469598103934665603ULL;
    for(long i=p+1;i<=e;i++){h^=tape[i];h*=1099511628211ULL;}
    printf("%ld %llu %016llx\n",N/2-p,t,(unsigned long long)h);}
  int nq=S[q][b];if(nq<0){printf("HALT %llu\n",t);return 0;}
  tape[p]=W[q][b];lastd=Mv[q][b];p+=lastd;q=nq;t++;if(p<lo)lo=p;if(p>hi)hi=p;
 }return 0;}
