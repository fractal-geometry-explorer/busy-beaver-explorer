// at D-turns: histogram of left block lengths mod 4 by index from head (1=adjacent), and g mod 4
#include <stdio.h>
#include <stdlib.h>
int N=1<<26;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long nr=0; long long H[6][4]={0},G[4]={0}; long long bad=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0){ nr++;
    long j=h; while(t[j]==0)j++; long g=j-h; G[g%4]++;
    long i=h-1; for(int idx=1;idx<6;idx++){ long e=i; while(i>=lo&&t[i])i--; long L=e-i; if(L==0)break;
       if(t[i-1]==0) { /* left end: block before double zero */ if(idx<6) ; break;}
       H[idx][L%4]++; i--; }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
 printf("rounds %lld  g mod4: %lld %lld %lld %lld\n",nr,G[0],G[1],G[2],G[3]);
 for(int i=1;i<6;i++) printf("block %d: %lld %lld %lld %lld\n",i,H[i][0],H[i][1],H[i][2],H[i][3]);}
