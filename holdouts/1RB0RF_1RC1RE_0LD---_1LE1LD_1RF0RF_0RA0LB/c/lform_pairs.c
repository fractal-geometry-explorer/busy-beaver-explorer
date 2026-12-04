// lform_pairs MACHINE STEPS EVERY W: sample the tape every EVERY steps (after STEPS/10); between the big block and W cells
// left of the head, count pairs (length of a 0-run, length of the 1-run after it).
// L-form statistics: sample tape every E steps; runs strictly between the big block and h-W; print pair counts (0-run len, next 1-run len)
#include <stdio.h>
#include <stdlib.h>
int NS[6][2],WR[6][2],MV[6][2];
long long P[40][40];
int main(int c,char**v){const char*s=v[1];for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
 long long N=atoll(v[2]),E=atoll(v[3]);int W=atoi(v[4]);int SZ=1<<24;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;
 for(long long i=0;i<N;i++){int y=t[h];int ns=NS[q][y];if(ns<0)return 0;t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;
  if(i%E==0&&i>N/10){ // find big block end
    long long x=lo, best=0,be=0; while(x<=hi){long long s0=x;int b=t[x];while(x<=hi&&t[x]==b)x++; if(b&&x-s0>best){best=x-s0;be=x;}}
    x=be; long long lim=h-W; int prev0=-1;
    while(x<lim){ long long s0=x;int b=t[x];while(x<lim&&t[x]==b)x++; if(x>=lim)break; long long L=x-s0; if(L>39)L=39;
      if(b==0) prev0=L; else { if(prev0>=0) P[prev0][L]++; prev0=-1; } }
  }}
 printf("rows: 0-run length, cols: following 1-run length 1..15\n");
 for(int a=1;a<16;a++){ printf("%2d:",a); for(int b=1;b<16;b++) printf(" %7lld",P[a][b]); printf("\n");}}
