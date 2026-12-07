// Every emission of the run from blank tape (README, "Timing of the halting chain"): at each sweep start whose blocks
// begin 4 2, print: cycle, step, start cell of the runner this emission froze (first even block after the new
// runner), its block value, the block touching it on the right (-1: background, -9: tape end), and the start cell of the
// nearest 0-block at or right of it.  Cells are absolute (0 = start cell).  usage: ./emissions START_STATE STEPS
// (START_STATE 0 = A for this machine, 5 = F for the twin, 3 = D for the mirror).  gcc -O2 -o emissions emissions.c
#include <stdio.h>
#include <stdlib.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1L<<23)
static unsigned char t[N];
int main(int argc,char**argv){ int s=atoi(argv[1]); long lim=atol(argv[2]); long p=N/2,lo=p,hi=p,cyc=0;
  for(long k=0;k<lim;k++){ int x=t[p]; int nx=Nx[s][x]; if(nx<0){printf("HALT\n");return 0;} t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p; if(p>hi)hi=p;
    if(s==5&&t[p-1]==1){ int ok=1; for(long i=lo-1;i<p-1;i++) if(t[i]){ok=0;break;} if(ok){ cyc++;
      long q=p-1; int b0=0; while(t[q]){b0++;q++;} q++; int b1=0; while(t[q]){b1++;q++;} q++;
      // count runners
      int em=(b0==4&&b1==2);
      if(em){ long st=-1; int v=-1,nxv=-2; long z=-1; long qa=q; while(qa<hi+2){ long s0=qa; int b=0; while(t[qa]){b++;qa++;} qa++; if(b%2==0){ st=s0; v=b; int c=0; long q2=qa; while(t[q2]){c++;q2++;} nxv=c; if(q2>hi+1) nxv=-9; break;} }
        // nearest 0-block at or after st
        long qb=st; while(qb>=0&&qb<hi+2){ long s0=qb; int b=0; while(t[qb]){b++;qb++;} qb++; if(b==0){ z=s0; break;} }
        printf("%ld %ld %ld %d %d %ld\n",cyc,k,st<0?-1:st-N/2,v,nxv,z<0?-1:z-N/2); }
      } } }
}
