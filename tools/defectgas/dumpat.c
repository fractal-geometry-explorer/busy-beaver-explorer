// dumpat: at step T print state, head position from the left edge, and the cells from head-R to head+R ('_' never visited).
// usage: dumpat M T R
#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){ const char*m=argv[1]; long long T=(long long)atof(argv[2]); long R=atol(argv[3]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1L<<27; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0;
  for(long long n=0;n<T;n++){ int r=tp[p]; int d=D[st][r]; tp[p]=W[st][r]; st=S[st][r]; p+=d; if(p<lo)lo=p; if(p>hi)hi=p; }
  printf("%c %ld ",'A'+st,p-lo); for(long x=p-R;x<=p+R;x++) putchar(x<lo||x>hi?'_':'0'+tp[x]); puts(""); }
