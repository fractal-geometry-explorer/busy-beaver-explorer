// Emission rows for py/emap.py: at every emission sweep start (blocks begin 4 2), print "E cycle step : cell:block ..." for
// every non-background block of the whole tape (cells from the gadget's first cell).  With EVERY > 1 only emissions
// k, k+1 for k = 0, EVERY, 2 EVERY, ... (pairs).  usage: ./emap_dump START STEPS [EVERY]   (START 0 = A, 5 = F, 3 = D)
#include <stdio.h>
#include <stdlib.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1L<<24)
static unsigned char t[N];
long EVERY=1,ecount=0;
int main(int argc,char**argv){ if(argc>3) EVERY=atol(argv[3]); int s=atoi(argv[1]); long lim=atol(argv[2]); long p=N/2,lo=p,hi=p,cyc=0;
  for(long k=0;k<lim;k++){ int x=t[p]; int nx=Nx[s][x]; if(nx<0){printf("HALT %ld\n",k);return 0;} t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p; if(p>hi)hi=p;
    if(s==5&&t[p-1]==1){ int ok=1; for(long i=lo-1;i<p-1;i++) if(t[i]){ok=0;break;} if(ok){ cyc++;
      long q=p-1; int b0=0; while(t[q]){b0++;q++;} q++; int b1=0; long q1=q; while(t[q1]){b1++;q1++;}
      if(b0==4&&b1==2&&((ecount++%EVERY)<2)){ printf("E %ld %ld :",cyc,k); long qa=p-1; long idx=0; long stop=-1; int seenwall=0; long i1=-1;
        while(qa<=hi+1){ int b=0; while(t[qa]){b++;qa++;} qa++; if(b!=3){ printf(" %ld:%d",qa-1-b-(p-1),b); if(idx>=2&&i1<0) i1=idx; if(idx>=2&&b%2==0&&stop<0) stop=idx; }
          idx++; long need = 3*(i1<0?0:i1)+30; (void)need; }
        printf(" | %ld\n", qa>hi+1? -1L: 0L); } } } }
  printf("END %ld\n",cyc);
}
