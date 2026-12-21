// at D-turns: count irregular tokens on whole tape. left closed blocks (excluding b1 and the leftmost block) not 2 mod 4;
// right: chains with even k, gaps z (>=2) not 2 mod 4, adjacencies '11' (defects). Histogram of totals and of each kind.
#include <stdio.h>
#include <stdlib.h>
int N=1<<27;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 unsigned char*t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long nr=0; long long H[4][32]={0}; long long tot[32]={0};
 long long every=T/20000; if(every<1)every=1; long long last=-every;
 for(long long k=0;k<T;k++){int r=t[h];
  if(st==3&&r==0 && k-last>=every){ last=k; nr++; int cL=0,cK=0,cZ=0,cD=0;
    long i=h-1; int idx=0; while(1){ long e=i; while(i>=lo&&t[i])i--; long L=e-i; if(L==0)break; idx++; int leftmost=(t[i-1]==0); if(idx>1 && !leftmost && L%4!=2) cL++; if(leftmost)break; i--; }
    long j=h; while(j<=hi&&t[j]==0)j++;
    while(j<=hi){ long kk=1; while(t[j+1]==0&&t[j+2]==1){kk++; j+=2;}
       long z=j+1; while(z<=hi&&t[z]==0)z++; if(z>hi){ break;}
       if(kk%2==0)cK++; long zz=z-j-1; if(zz==0)cD++; else if(zz%4!=2) cZ++; j=z; }
    int T2=cL+cK+cZ+cD; tot[T2<31?T2:31]++; H[0][cL<31?cL:31]++; H[1][cK<31?cK:31]++; H[2][cZ<31?cZ:31]++; H[3][cD<31?cD:31]++;
  }
  int s2=nx[st][r]; if(s2<0){printf("halt\n");return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h; }
 printf("samples %lld\ntotal:",nr); for(int i=0;i<32;i++) if(tot[i]) printf(" %d:%lld",i,tot[i]);
 const char*nm[4]={"leftblk","evenchain","gap","defect"};
 for(int q=0;q<4;q++){printf("\n%s:",nm[q]); for(int i=0;i<32;i++) if(H[q][i]) printf(" %d:%lld",i,H[q][i]);} printf("\n");}
