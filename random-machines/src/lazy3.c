// Rigorous trap bound via lazily revealed write bits.
// A transition's write bit is "revealed" once some cell whose content came from it is read.
// Unrevealed bits are iid fair coins given the revealed history. For each visited state r we
// compute EXACTLY (by branching on unrevealed bits, weight 1/2 each) the probability that the
// walk from r (tau redirected to r) survives Lmark steps on used transitions only.
// S'(L) = sum over r of that probability  >=  E[#trap states | revealed history].
// Also reports the actual trap count (plain trial with the true bits, 20000 steps).
// lazy3: as lazy2, but the L = 1000 survival weight is also split by the NUMBER of splice reads on the
// branch (0, 1, 2, 3 or more), and each S line ends with those four weights and the number of used
// transitions. A splice read is a read of an unrevealed bit at a state with both transitions used.
// usage: lazy3 N machines seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
static long N, ORG; static uint8_t *wr,*mvR,*used,*tape,*rev; static int32_t *nx,*lastw,*ov; static int8_t *asg;
#define NM 4
static const long Lm[NM]={30,100,300,1000};
static double acc[NM], accs[NM], acck[4], pruned; static long nodes, nodecap; static int capped;
static long *ulp; static uint8_t *ulv;
static void dfs(int st,long pos,long d,double w,int spl){
  for(;;){
    if(++nodes>nodecap){capped=1; pruned+=w; return;}
    for(int m=0;m<NM;m++) if(d==Lm[m]){ acc[m]+=w; if(spl) accs[m]+=w; if(m==NM-1) acck[spl>3?3:spl]+=w; }
    if(d>=Lm[NM-1]) return;
    long c=ORG+pos; int32_t e = ov[c]>=0 ? ov[c] : lastw[c]; int v;
    if(e<0) v=0;
    else if(rev[e]) v=wr[e];
    else if(asg[e]>=0) v=asg[e];
    else { // branch on the unrevealed bit of e
      if(w<1e-12){ pruned+=w; return; }
      int both = used[2L*st] && used[2L*st+1]; for(int b=0;b<2;b++){ asg[e]=(int8_t)b;
        long i=2L*st+b; if(used[i]){ int32_t old=ov[c]; ov[c]=(int32_t)i; dfs(nx[i],pos+(mvR[i]?1:-1),d+1,w*0.5,spl+both); ov[c]=old; } }
      asg[e]=-1; return;
    }
    long i=2L*st+v; if(!used[i]) return;          // walk needs a fresh transition: escapes
    int32_t old=ov[c]; ov[c]=(int32_t)i;
    // continue iteratively; restore overlay on return via recursion on the remainder
    dfs(nx[i],pos+(mvR[i]?1:-1),d+1,w,spl); ov[c]=old; return;
  }
}
static long trial(int st,long pos,long L){
  long nlog=0,res=-1;
  for(long t=0;t<L;t++){ int sym=tape[ORG+pos]; long i=2L*st+sym; if(!used[i]){res=t;break;}
    if(wr[i]!=sym){ulp[nlog]=pos;ulv[nlog]=sym;nlog++;tape[ORG+pos]=wr[i];} pos+=mvR[i]?1:-1; st=nx[i]; }
  while(nlog>0){nlog--;tape[ORG+ulp[nlog]]=ulv[nlog];} return res;
}
int main(int argc,char**argv){
  N=atol(argv[1]); long M=atol(argv[2]); rs=atol(argv[3])*99991+5; nodecap=2000000;
  double xs[]={0.005,0.01,0.02,0.05}; int NX=4; long TMAX=20000000, TL=20000;
  ORG=TMAX+TL+2000; long TS=2*ORG+16;
  tape=calloc(TS,1); lastw=malloc(4*TS); ov=malloc(4*TS); for(long c=0;c<TS;c++){lastw[c]=-1;ov[c]=-1;}
  wr=malloc(2*N); mvR=malloc(2*N); used=malloc(2*N); rev=malloc(2*N); asg=malloc(2*N); nx=malloc(8*N);
  uint8_t *vis=malloc(N); ulp=malloc(8*TL); ulv=malloc(TL);
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mvR[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(used,0,2*N); memset(rev,0,2*N); memset(asg,-1,2*N); memset(vis,0,N);
    long nused=0,pos=0,lo=0,hi=0; int st=0; vis[0]=1; int k=0; long sincefresh=0;
    for(long t=0;t<TMAX && k<NX;t++){
      long c=ORG+pos; if(lastw[c]>=0) rev[lastw[c]]=1;   // reading reveals the bit that wrote this cell
      int sym=tape[c]; long i=2L*st+sym; int fresh=0;
      if(!used[i]){used[i]=1;nused++;fresh=1;sincefresh=0;} else sincefresh++;
      tape[c]=wr[i]; lastw[c]=(int32_t)i; pos+=mvR[i]?1:-1; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      int target=nx[i];
      if(fresh && nused>=xs[k]*2*N){
        for(int q=0;q<NM;q++){acc[q]=0;accs[q]=0;acck[q]=0;} pruned=0; long V=0,traps=0,ncap=0;
        for(long r=0;r<N;r++) if(vis[r]){
          V++; nx[i]=(int32_t)r;
          nodes=0; capped=0; dfs((int)r,pos,0,1.0,0); if(capped) ncap++;
          if(trial((int)r,pos,TL)<0) traps++;
          nx[i]=target;
        }
        printf("S %ld %.3f %ld %ld",N,xs[k],V,traps); for(int q=0;q<NM;q++) printf(" %.4f",acc[q]); printf(" %.2e %ld",pruned,ncap); for(int q=0;q<NM;q++) printf(" %.4f",accs[q]); for(int q=0;q<4;q++) printf(" %.5f",acck[q]); printf(" %ld\n",nused); fflush(stdout);
        k++;
      }
      if(!vis[target]) vis[target]=1;
      st=target;
      if(sincefresh>50*N+20000) break;
    }
    for(long c=lo-2;c<=hi+2;c++){ tape[ORG+c]=0; lastw[ORG+c]=-1; }
  }
}
