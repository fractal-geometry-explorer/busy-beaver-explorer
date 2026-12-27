// epi: at the first slow-edge (left) extension after each gap of >= GAP steps without one, and at the last of each episode,
// print step and block lengths (runs of 1s between single 0s; 'z' for an extra 0) from the edge.  usage: epi M STEPS GAP
#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){ const char*m=argv[1]; long long N=(long long)atof(argv[2]); long long GAP=(long long)atof(argv[3]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1L<<27; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0; long long last=-1; long cnt=0;
  for(long long n=0;n<N;n++){ int r=tp[p]; if(H[st][r]){printf("HALT\n");break;} int d=D[st][r]; tp[p]=W[st][r]; st=S[st][r]; p+=d; if(p>hi)hi=p;
    if(p<lo){ lo=p; cnt++; if(n-last>=GAP){ printf("%lld %ld %c@%ld ",n,cnt,'A'+st,p-lo); long run=0; for(long x=lo+1;x<=hi;x++){ if(tp[x])run++; else { if(run)printf("%ld",run>9?9:run); else putchar('z'); run=0; } } puts(""); } last=n; } }
}
