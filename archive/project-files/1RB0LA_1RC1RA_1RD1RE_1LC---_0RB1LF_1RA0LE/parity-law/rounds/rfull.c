// print right side chains (k,z) at D-turns, every m-th D-turn, after step T0
#include <stdio.h>
#include <stdlib.h>
int N=1<<26;
int main(int c,char**v){long long T=atoll(v[1]),T0=atoll(v[2]); long long m=atoll(v[3]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long nd=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0){ nd++; if(k>=T0 && nd%m==0){ long j=h; while(j<=hi&&t[j]==0)j++; printf("g%ld |",j-h);
    while(j<=hi){ long kk=1; while(t[j+1]==0&&t[j+2]==1){kk++; j+=2;} long z=j+1; while(z<=hi&&t[z]==0)z++;
      if(z>hi){printf(" %ld$",kk);break;} printf(" %ld%s%ld",kk,(z-j-1)%4==0?"_":".",z-j-1); j=z; } printf("\n"); } }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
}
