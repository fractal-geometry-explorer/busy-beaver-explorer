// Test of the "stuck lemma".
// Run a random halt-free N-state 2-symbol machine. Each time the share of the table used
// first reaches one of the checkpoints, pause right after that fresh transition tau has
// written and moved. For EVERY visited state r, pretend tau's target is r and run on,
// allowing only already-used transitions:
//   escape = needs an unused transition within L steps  (would keep exploring)
//   trap   = runs L steps on old transitions only        (stuck, as far as we can tell)
// Output per checkpoint: N, x, V, #traps, sum of escape times, trap ages (# fresh
// transitions since r was first visited), and an escape-time histogram.
// usage: trap N machines L seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}

static long N; static uint8_t *wr,*mvR,*used,*vis,*tape; static int32_t *nx; static long ORG;
static long *ulog_p; static uint8_t *ulog_v;

// run from state st, head pos, using only used transitions; return steps until an unused
// transition is needed, or -1 if none needed within L steps. Tape restored afterwards.
static int32_t *rhead,*rnext,*rsrc,*dist,*bq;
static uint32_t *stamp; static uint32_t curstamp; static long g_distinct, g_disp, g_min, g_max;
static long trial(int st,long pos,long L){
  long nlog=0,res=-1, p0=pos; curstamp++; g_distinct=0; g_min=g_max=pos;
  for(long t=0;t<L;t++){
    int sym=tape[ORG+pos]; long i=2L*st+sym;
    if(!used[i]){res=t;break;}
    if(stamp[i]!=curstamp){stamp[i]=curstamp;g_distinct++;}
    if(wr[i]!=sym){ulog_p[nlog]=pos;ulog_v[nlog]=sym;nlog++;tape[ORG+pos]=wr[i];}
    pos+=mvR[i]?1:-1; st=nx[i]; if(pos<g_min)g_min=pos; if(pos>g_max)g_max=pos;
  }
  g_disp=pos-p0;
  while(nlog>0){nlog--;tape[ORG+ulog_p[nlog]]=ulog_v[nlog];}
  return res;
}

int main(int argc,char**argv){
  N=atol(argv[1]); long M=atol(argv[2]), L=atol(argv[3]); rs=atol(argv[4])*104729+17;
  double xs[]={0.002,0.005,0.01,0.02,0.05,0.1,0.2,0.3}; int NX=8;
  long B=2000*N+100000; ORG=B+L+8;
  tape=calloc(2*ORG+16,1); wr=malloc(2*N); mvR=malloc(2*N); used=malloc(2*N); vis=malloc(N);
  nx=malloc(4*2*N); long *firstv=malloc(sizeof(long)*N);
  ulog_p=malloc(sizeof(long)*L); stamp=calloc(2*N,4); rhead=malloc(4*N); rnext=malloc(4*2*N); rsrc=malloc(4*2*N); dist=malloc(4*N); bq=malloc(4*N); ulog_v=malloc(L);
  long *ages=malloc(sizeof(long)*N);
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mvR[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(used,0,2*N); memset(vis,0,N);
    long nused=0,pos=0,lo=0,hi=0; int st=0; vis[0]=1; firstv[0]=0; int k=0; long sincefresh=0;
    for(long t=0;t<B && k<NX;t++){
      int sym=tape[ORG+pos]; long i=2L*st+sym; int fresh=0;
      if(!used[i]){used[i]=1;nused++;fresh=1;sincefresh=0;} else sincefresh++;
      tape[ORG+pos]=wr[i]; pos+=mvR[i]?1:-1; int newrec=(pos<lo)||(pos>hi); if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      int target=nx[i];
      if(fresh && nused>=xs[k]*2*N){
        { long qs=i/2; for(long u=0;u<N;u++){rhead[u]=-1;dist[u]=-1;}
          for(long j=0;j<2*N;j++) if(used[j] && j!=i){ long v=nx[j]; rsrc[j]=j/2; rnext[j]=rhead[v]; rhead[v]=j; }
          long h=0,tl=0; bq[tl++]=qs; dist[qs]=0;
          while(h<tl){ long v=bq[h++]; for(long j=rhead[v];j>=0;j=rnext[j]){ long u=rsrc[j]; if(dist[u]<0){dist[u]=dist[v]+1; bq[tl++]=u;} } }
          long cnt[32]={0}; for(long u=0;u<N;u++) if(vis[u]&&dist[u]>=0&&dist[u]<32) cnt[dist[u]]++;
          printf("D %ld %.3f %ld %ld",N,xs[k],nused,0L); for(int d=0;d<32;d++) printf(" %ld",cnt[d]); printf("\n"); }
        long V=0,traps=0,esum=0,na=0; long hist[8]={0};   // escape times 0,1,2,3,4-7,8-15,16-63,64+
        for(long r=0;r<N;r++) if(vis[r]){
          V++; nx[i]=(int32_t)r;
          long e=trial((int)r,pos,L);
          if(e<0){traps++;ages[na++]=nused-firstv[r];printf("T %ld %.3f %d %ld %ld %ld %ld %ld %ld %d\n",N,xs[k],newrec,nused-firstv[r],g_distinct,g_disp,g_max-g_min,mvR[i]?hi-pos:pos-lo,V,dist[r]);}
          else{esum+=e; int b=e<4?e:e<8?4:e<16?5:e<64?6:7; hist[b]++;}
        }
        nx[i]=target;
        printf("C %ld %.3f %ld %ld %ld %d",N,xs[k],V,traps,esum,newrec);
        printf(" |");for(int b=0;b<8;b++)printf(" %ld",hist[b]);
        printf(" | ages");for(long a=0;a<na;a++)printf(" %ld",ages[a]);
        printf("\n"); fflush(stdout);
        k++;
      }
      if(!vis[target]){vis[target]=1;firstv[target]=nused;}
      st=target;
      if(sincefresh>50*N+20000) break;    // stuck in practice
    }
    memset(tape+ORG+lo,0,hi-lo+1);
  }
}
