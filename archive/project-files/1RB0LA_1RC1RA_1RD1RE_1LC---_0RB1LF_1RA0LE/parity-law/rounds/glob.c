// at D-turns: list finite 0-runs on whole tape (excluding the head's run) that are odd>=3; side and length
#include <stdio.h>
#include <stdlib.h>
int N=1<<26;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long nr=0; long long hist[2][64]={0}; long long leftlen[64]={0};
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0){ nr++;
    // scan from first 1 to last 1
    long a=lo; while(a<=hi&&!t[a])a++; long b=hi; while(b>=lo&&!t[b])b--;
    long i=a; while(i<=b){ if(t[i]){i++;continue;} long j=i; while(t[j]==0)j++; long L=j-i;
       if(!(h>=i&&h<j)){ int side=j<=h?0:1; if(side==0){ if(L<64) leftlen[L]++; } else if(L%2&&L>1) hist[1][L<64?L:63]++; }
       i=j; }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
 printf("rounds %lld\nleft 0-run lengths:",nr); for(int L=0;L<64;L++) if(leftlen[L]) printf(" %d:%lld",L,leftlen[L]);
 printf("\nright odd>=3:"); for(int L=0;L<64;L++) if(hist[1][L]) printf(" %d:%lld",L,hist[1][L]); printf("\n");}
