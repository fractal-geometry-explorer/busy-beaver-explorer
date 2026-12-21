#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2];
int main(int argc,char**argv){
  const char*T="1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB";
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*g=T+7*i+3*r; if(g[0]=='-'){S[i][r]=-1;continue;} W[i][r]=g[0]-'0';D[i][r]=g[1]=='R'?1:-1;S[i][r]=g[2]-'A';}
  long N=atol(argv[1]); int every=atoi(argv[2]);
  int SZ=1<<25; unsigned char*t=calloc(SZ,1); long p=SZ/2; int s=0; long lo=p,hi=p; int ev=0;
  for(long k=0;k<N;k++){
    int r=t[p]; if(S[s][r]<0){printf("HALT %ld\n",k);return 0;} t[p]=W[s][r]; int d=D[s][r]; s=S[s][r]; p+=d; if(p>hi)hi=p;
    if(p<lo){lo=p; ev++; if(ev%every==0){ printf("%ld %c %ld ",k,'A'+s,p-SZ/2); for(long x=p;x<=hi;x++) putchar('0'+t[x]); putchar('\n');}}
  }
}
