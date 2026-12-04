// synth_twoform MACHINE TRIALS STEPS G STATE OFF SEED MAXRUN: big block, then G cells of random odd runs of both symbols
// (the form left of the head), then G cells of single 0s and odd 1-runs (the form right of the head), tail 11, blank;
// head at the boundary + OFF in STATE. Counts halts.
// big block, then L-form (random odd runs of 0s and 1s) of G cells, then R-form (odd 1-runs, single 0s) of G cells, tail 11, blank.
// head at the L/R boundary (offset OFF) in state Q. Count halts.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int NS[6][2],WR[6][2],MV[6][2];
unsigned long long rs=88172645463325252ULL; unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int c,char**v){const char*s=v[1];for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
 int trials=atoi(v[2]); long long N=atoll(v[3]); int G=atoi(v[4]); int Q=v[5][0]-'A'; int OFF=atoi(v[6]); rs+=atoi(v[7]); int maxrun=atoi(v[8]);
 int SZ=1<<22; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<trials;tr++){ memset(t,0,SZ); long long b=SZ/2; long long x=b; int n=4*(rnd()%50)+3; t[x++]=0; for(int i=0;i<n;i++)t[x++]=1; t[x++]=0;
   long long end=x+G; int bit=1; while(x<end){ int L=2*(rnd()%maxrun)+1; for(int i=0;i<L;i++)t[x++]=bit; bit^=1; }
   if(bit==1){ t[x++]=0; } // end L-form with a 0-run? ensure last run was 0s: if next bit is 1, last written was 0 run
   long long bd=x; end=x+G; while(x<end){ int L=(rnd()%3==0?1:2*(rnd()%4)+1); for(int i=0;i<L;i++)t[x++]=1; t[x++]=0; }
   t[x++]=1; t[x++]=1;
   long long h=bd+OFF; int q=Q;
   long long i; for(i=0;i<N;i++){int y=t[h];int ns=NS[q][y];if(ns<0){halts++; if(halts<=3) printf("halt trial %d step %lld at %lld (boundary %lld, end %lld)\n",tr,i,h-b,bd-b,x-b); break;} t[h]=WR[q][y];h+=MV[q][y];q=ns; if(h<10||h>SZ-10)break;}
 }
 printf("Q %c OFF %d maxrun %d: halts %d / %d\n",'A'+Q,OFF,maxrun,halts,trials);}
