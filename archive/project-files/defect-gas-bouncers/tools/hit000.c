// count states with which a head moving in direction d first steps onto the near 0 of "000" followed (beyond) by 1
#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){
  char*m=argv[1]; long long N=atoll(argv[2]); int dd=argv[3][0]=='R'?1:-1; int nz=atoi(argv[4]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  int L=1<<25; unsigned char*tp=calloc(L,1); long p=L/2; int st=0; long long c[6][2]={{0}}; long long first[6]={0};
  long long cnt0[8]={0};
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);break;}
    int d=D[st][r]; tp[p]=W[st][r]; p+=d; st=S[st][r];
    if(d==dd){ int ok=1; for(int k=0;k<nz;k++) if(tp[p+k*dd]) ok=0; if(ok){ int beyond=tp[p+nz*dd]; c[st][beyond]++; if(beyond&&!first[st])first[st]=n;} }
  }
  for(int s=0;s<6;s++) if(c[s][0]||c[s][1]) printf("%c: then0 %lld then1 %lld (first with 1 at %lld)\n",'A'+s,c[s][0],c[s][1],first[s]);
}
