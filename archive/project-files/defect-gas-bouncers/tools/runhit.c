// count (arrival state, run length, run symbol) when a head moving in direction d steps onto the cell just before a run of >=2 equal cells
#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
long long c[6][2][12]; long long last[6][2][12];
int main(int argc,char**argv){
  char*m=argv[1]; long long N=atoll(argv[2]); int dd=argv[3][0]=='R'?1:-1;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  int L=1<<26; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0;
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT %lld\n",n);break;}
    int d=D[st][r]; tp[p]=W[st][r]; p+=d; st=S[st][r]; if(p<lo)lo=p; if(p>hi)hi=p;
    if(d==dd){ long q=p+dd; int v=tp[q]; if(tp[q+dd]==v && tp[p]!=v){ int k=0; while(k<11 && tp[q+k*dd]==v && q+k*dd>lo+0 && q+k*dd<hi) k++; if(q+k*dd<=lo||q+k*dd>=hi) k=0; /* blank end */ c[st][v][k]++; last[st][v][k]=n; } }
  }
  for(int s=0;s<6;s++)for(int v=0;v<2;v++)for(int k=0;k<12;k++) if(c[s][v][k]) printf("arrive %c  run %c^%d%s : %lld  (last %lld)\n",'A'+s,'0'+v,k,k==0?"(end)":"",c[s][v][k],last[s][v][k]);
}
