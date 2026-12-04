// synth_garden MACHINE TRIALS STEPS G MODE SEED STATE: tape 0 1^n 0 (n = 3 mod 4), then a random garden of G cells with
// single 0s and odd 1-runs (env ANY=1: 1-runs of any length 1-8; DZ=1: occasional double 0), then a tail (MODE 1:
// (10)^m 1, 2: 11, 3: 1^L), blank; head on the left 0 in STATE (3 = D, as at a real left turn). Counts halts.
// synthetic tapes: 0 1^n 0 then a random R-form garden of G cells (odd 1-runs, single 0s), then a tail, then blank.
// head at the left end in the state of a real left turn (found by running the real machine and recording the state and offset)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int NS[6][2],WR[6][2],MV[6][2];
unsigned long long rs=88172645463325252ULL; unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int main(int c,char**v){const char*s=v[1];for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=s+q*7+y*3;if(p[2]=='-'){NS[q][y]=-1;continue;}WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS[q][y]=p[2]-'A';}
 int trials=atoi(v[2]); long long N=atoll(v[3]); int G=atoi(v[4]); int mode=atoi(v[5]); rs+=atoi(v[6]);
 int SZ=1<<22; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<trials;tr++){ memset(t,0,SZ); long long b=SZ/2; long long x=b; int n=4*(rnd()%50)+3; t[x++]=0; for(int i=0;i<n;i++)t[x++]=1; t[x++]=0;
   long long end=x+G; while(x<end){ int L=(getenv("ANY")?1+rnd()%8:(rnd()%3==0?1:2*(rnd()%4)+1)); if(getenv("DZ")&&rnd()%40==0){t[x++]=0;} for(int i=0;i<L;i++)t[x++]=1; t[x++]=0; }
   // tail
   if(mode==1){ int m=rnd()%12; for(int i=0;i<m;i++){t[x++]=1;t[x++]=0;} t[x++]=1; } // (10)^m 1 then blank (tz = rest)
   else if(mode==2){ t[x++]=1; t[x++]=1; }  // ... 11 then blank
   else { int L=1+rnd()%8; for(int i=0;i<L;i++)t[x++]=1; }
   long long h=b; int q=atoi(v[7]);  // start: head on the left 0, state given
   long long i; for(i=0;i<N;i++){int y=t[h];int ns=NS[q][y];if(ns<0){halts++; if(halts<=3) printf("halt trial %d step %lld at %lld (tape end %lld)\n",tr,i,h-b,x-b); break;} t[h]=WR[q][y];h+=MV[q][y];q=ns; if(h<10||h>SZ-10)break;}
 }
 printf("mode %d: halts %d / %d\n",mode,halts,trials);}
