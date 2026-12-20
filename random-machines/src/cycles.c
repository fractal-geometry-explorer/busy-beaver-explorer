// Count simple directed cycles of length k in random digraphs where every node has
// d out-edges to uniformly random nodes (d=1: random functional graph; d=2: the
// transition graph of a random 2-symbol Turing machine, ignoring tape).
// Each cycle is counted once (rooted at its smallest node). usage: cycles N d graphs kmax seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static long N; static int d, kmax; static int32_t *adj; static long cnt[64]; static int32_t path[64]; static uint8_t *on;
static void dfs(long root,long v,int len){
  for(int e=0;e<d;e++){
    long w=adj[v*d+e];
    if(e>0 && w==adj[v*d+e-1]) continue;           // parallel edges count once
    if(w==root){ cnt[len]++; continue; }
    if(w<root || on[w] || len==kmax) continue;
    on[w]=1; dfs(root,w,len+1); on[w]=0;
  }
}
int main(int argc,char**argv){
  N=atol(argv[1]); d=atoi(argv[2]); long G=atol(argv[3]); kmax=atoi(argv[4]); rs=atol(argv[5])*7+1;
  adj=malloc(4*N*d); on=calloc(N,1);
  for(long g=0;g<G;g++){
    for(long i=0;i<N*d;i++) adj[i]=(int32_t)(rnd()%N);
    for(long v=0;v<N;v++){ if(d==2 && adj[2*v]>adj[2*v+1]){int32_t t=adj[2*v];adj[2*v]=adj[2*v+1];adj[2*v+1]=t;}
    }
    for(long v=0;v<N;v++){ on[v]=1; dfs(v,v,1); on[v]=0; }
  }
  printf("N=%ld d=%d graphs=%ld  mean # cycles of length k:",N,d,G);
  for(int k=1;k<=kmax;k++) printf(" %.2f",(double)cnt[k]/G);
  printf("\n");
}
