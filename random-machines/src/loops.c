// Static loop features of random halt-free N-state machines, regenerated with exactly the
// same random stream as tmlate (seed given), so they line up with ceil_N.txt outcomes.
// For every simple cycle of length <= K in the transition graph (edges = transitions
// (q,a) -> target), record its net head displacement (sum of +-1 moves).
// Output per machine: s balanced unbalanced balanced_near unbalanced_near selfloops
//   "near" = cycle contains a state within BFS distance <= D of the start state.
// usage: loops N machines seed K D
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
static long N; static int K,D; static uint8_t *mvR,*on; static int32_t *nx,*dist;
static long bal,unb,baln,unbn,selfl; static int near_flag;
static void dfs(long root,long v,int len,int disp,int nearc){
  for(int a=0;a<2;a++){
    long i=2*v+a; long w=nx[i]; int d2=disp+(mvR[i]?1:-1);
    if(w==root){ if(d2==0){bal++; if(nearc)baln++;} else {unb++; if(nearc)unbn++;} if(len==1) selfl++; continue; }
    if(w<root || on[w] || len==K) continue;
    on[w]=1; dfs(root,w,len+1,d2,nearc || (dist[w]>=0 && dist[w]<=D)); on[w]=0;
  }
}
int main(int argc,char**argv){
  N=atol(argv[1]); long S=atol(argv[2]); rs=strtoull(argv[3],0,10)*0x2545F4914F6CDD1DULL+12345; K=atoi(argv[4]); D=atoi(argv[5]);
  uint8_t *wr=malloc(2*N); mvR=malloc(2*N); nx=malloc(4*2*N); on=calloc(N,1); dist=malloc(4*N); int32_t *q=malloc(4*N);
  for(long s=0;s<S;s++){
    for(long i=0;i<2*N;i++){ uint64_t r=below(4*(uint64_t)N); wr[i]=r&1; mvR[i]=(r>>1)&1; nx[i]=(int32_t)(r>>2); }
    for(long v=0;v<N;v++) dist[v]=-1; long h=0,t=0; q[t++]=0; dist[0]=0;
    while(h<t){ long v=q[h++]; for(int a=0;a<2;a++){ long w=nx[2*v+a]; if(dist[w]<0){dist[w]=dist[v]+1;q[t++]=w;} } }
    bal=unb=baln=unbn=selfl=0;
    for(long v=0;v<N;v++){ if(dist[v]<0) continue; on[v]=1; dfs(v,v,1,0,dist[v]<=D); on[v]=0; }
    printf("%ld %ld %ld %ld %ld %ld %ld\n",s,bal,unb,baln,unbn,selfl,t);
  }
}
