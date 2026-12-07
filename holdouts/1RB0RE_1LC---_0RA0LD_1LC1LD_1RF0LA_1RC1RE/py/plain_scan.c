// Plain rows (README, "Timing of the halting chain"): "4 2 D^g1 w1 ... D^gK wK D^M", a runner just emitted and K frozen
// walls (1 or 5), nothing else.  Runs each row until a halt, MAXEM emissions, or the head passes the last wall (the
// runners have left the row).  Prints the halting rows (gap:wall ...) with the number of emissions before the halt.
// The last wall is kept a 1 (the chain ends at a 1-wall).  usage: ./plain_scan K MAXEM part nparts  (env GR=g1max,...)
//   gcc -O2 -o plain_scan plain_scan.c && GR=12,10,8,8,6,8 ./plain_scan 6 14 0 1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1<<14)
#define OFF 1024
static unsigned char t[N];
static int put(int q,int k){ for(int i=0;i<k;i++) t[q++]=1; t[q++]=0; return q; }
static int putD(int q,int n){ for(int j=0;j<n;j++){t[q++]=1;t[q++]=1;t[q++]=1;t[q++]=0;} return q; }
int main(int argc,char**argv){
  int K=atoi(argv[1]),MAXEM=atoi(argv[2]),part=atoi(argv[3]),np=atoi(argv[4]); int GR[12]; for(int i=0;i<K;i++) GR[i]=8;
  char*e=getenv("GR"); if(e){ char*p=e; for(int i=0;i<K;i++){ GR[i]=strtol(p,&p,10); if(*p==',')p++; } }
  long tot=1; for(int i=0;i<K;i++) tot*=GR[i]*2; long halts=0, rows=0; long hist[64]={0};
  int g[12],w[12];
  for(long idx=part;idx<tot;idx+=np){ long r=idx; for(int i=0;i<K;i++){ g[i]=1+r%GR[i]; r/=GR[i]; w[i]=(r&1)?5:1; r>>=1; }
    if(w[K-1]==5) continue; // last wall: the halt needs a 1 there? keep only 1 (target); comment out to scan all
    rows++; memset(t,0,N); int q=OFF; q=put(q,4); q=put(q,2); for(int i=0;i<K;i++){ q=putD(q,g[i]); q=put(q,w[i]); } int end=q; putD(q,(N-OFF-q)/4-40);
    int p=OFF+1,s=5,lo=p,cyc=0,nem=0; int halted=0;
    for(long k=0;k<50000000;k++){ int x=t[p]; int nx=Nx[s][x]; if(nx<0){halted=1;break;} t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p;
      if(p>end+8) break;
      if(s==5&&t[p-1]==1){ int ok=1; for(int i=lo-1;i<p-1;i++) if(t[i]){ok=0;break;} if(ok){ cyc++;
        int qq=p-1,b0=0; while(t[qq]){b0++;qq++;} qq++; int b1=0; while(t[qq]){b1++;qq++;}
        if(cyc>1&&b0==4&&b1==2){ nem++; if(nem>MAXEM) break; } } } }
    if(halted){ halts++; hist[nem]++; printf("HALT em=%d",nem); for(int i=0;i<K;i++) printf(" %d:%d",g[i],w[i]); printf("\n"); fflush(stdout); }
  }
  fprintf(stderr,"rows %ld halts %ld; by emissions before halt:",rows,halts); for(int i=0;i<64;i++) if(hist[i]) fprintf(stderr," %d:%ld",i,hist[i]); fprintf(stderr,"\n");
}
