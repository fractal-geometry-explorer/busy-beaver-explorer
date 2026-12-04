// oddruns_sample MACHINE STEPS EVERY W: sample the tape every EVERY steps (after STEPS/10) and count maximal runs of equal
// cells of even length, leaving out the longest 1-run, runs touching the visited ends, runs within W cells of the head
// and runs ending within 30 cells of the right end.
// sample the tape every E steps; count maximal runs (0s and 1s) of even length, excluding the longest 1-run, runs touching the visited ends, and runs within W cells of the head
#include <stdio.h>
#include <stdlib.h>
int NS[6][2],WR[6][2],MV[6][2];
int main(int c,char**v){const char*s=v[1];for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
 long long N=atoll(v[2]),E=atoll(v[3]);int W=atoi(v[4]);int SZ=1<<24;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;
 long long samp=0,runs=0,ev0=0,ev1=0; long long evpos[8]={0};
 for(long long i=0;i<N;i++){int y=t[h];int ns=NS[q][y];if(ns<0){printf("HALT\n");return 0;}t[h]=WR[q][y];h+=MV[q][y];q=ns;if(h<lo)lo=h;if(h>hi)hi=h;
  if(i%E==0&&i>N/10){samp++; long long x=lo; long long best=0,bx=0;
   // find longest 1 run
   while(x<=hi){long long s0=x;int b=t[x];while(x<=hi&&t[x]==b)x++; if(b==1&&x-s0>best){best=x-s0;bx=s0;}}
   x=lo; while(x<=hi){long long s0=x;int b=t[x];while(x<=hi&&t[x]==b)x++; long long L=x-s0;
     if(s0==lo||x>hi||s0==bx) continue; if(s0<=h+W && x-1>=h-W) continue; if(hi-x<30) continue; runs++;
     if(L%2==0){ if(b)ev1++; else ev0++; } }
  }}
 printf("samples %lld runs %lld even0 %lld even1 %lld\n",samp,runs,ev0,ev1);}
