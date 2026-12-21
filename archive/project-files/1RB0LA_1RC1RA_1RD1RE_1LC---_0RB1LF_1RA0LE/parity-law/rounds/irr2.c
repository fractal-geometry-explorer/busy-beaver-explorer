// at D-turns: full left block list; print compact class string when it contains irregular (non-2mod4) block other than b1, sample
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N=1<<26;
int main(int c,char**v){long long T=atoll(v[1]); long long every=atoll(v[2]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long nr=0,ni=0; static long bl[1<<20];
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0){ nr++; int nb=0; long i=h-1;
    while(1){ long e=i; while(i>=lo&&t[i])i--; if(e==i)break; bl[nb++]=e-i; if(t[i-1]==0) break; i--; }
    int irr=0; for(int q=1;q<nb;q++) if(bl[q]%4!=2) irr=1;
    if(irr){ ni++; if(ni%every==0){ printf("%lld nb=%d: ",k,nb); for(int q=nb-1;q>=0;q--){ if(bl[q]%4!=2||q==0) printf("%ld",bl[q]); else printf("."); if(q==0||bl[q]%4!=2) printf(" ");} printf("\n");}}
  }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
 printf("rounds %lld irregular %lld\n",nr,ni);}
