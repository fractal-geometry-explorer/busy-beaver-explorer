// print full tape (RLE) at D-turns k in [from, from+cnt)
#include <stdio.h>
#include <stdlib.h>
int N=1<<26;
int main(int c,char**v){long long T=atoll(v[1]),from=atoll(v[2]),cnt=atoll(v[3]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long nr=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0){ if(nr>=from&&nr<from+cnt){ printf("%lld: ",k);
     long i=lo; while(i<=hi){int s=t[i]; long j=i; while(j<=hi&&t[j]==s)j++; if(h>=i&&h<j) printf("[%d^%ld@%ld] ",s,j-i,h-i); else if(s) printf("%ld ",j-i); else printf("_%ld ",j-i); i=j;} printf("\n");}
    nr++; if(nr>=from+cnt) return 0;}
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
 fprintf(stderr,"rounds %lld\n",nr);}
