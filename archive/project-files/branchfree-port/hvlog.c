// hvrun: the halving map `nxt` of lean/Halving.lean (Halving.halts_iff) for
//   1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC
// iterated with all halving rounds of one block in one step (py/halving.py `fast`), with wall-chain statistics.
// Lists are stacks with the block nearest the head last.  Frames: hv(L,a,m,R) and sw(A,T); A is kept in L, T in R.
// usage: hvrun plain N        same progress lines as `python3 py/halving.py run N`
//        hvrun run TARGET     checkpointed run (state in $LR_CKPT or ./ck; longrun contract)
//        hvrun check          verify the checkpoint
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <signal.h>
#include <math.h>
#include <unistd.h>
typedef uint64_t u64; static FILE*lg; static long LC=0; static inline void LOG(int c){ if(lg&&LC++<2000000) fputc(c,lg);}
#define NH 64
typedef struct {
  u64 magic, n, target, halted, fb, sw, a, m, nl, nr;
  u64 chains, inchain, maxv, maxu, pow2, nonwall_a0;
  double expect;
  u64 hist[NH][NH];       // [bitlen u][deficit = bitlen(odd part of u) - 1]; 0 = power of two = halt
  u64 best_def, best_n, best_u, best_bits;
  u64 maxlist, hash;
} Hdr;
static Hdr h; static u64 *L,*R; static u64 capL,capR;
static u64 fnv(const u64*a,u64 n,u64 x){ for(u64 i=0;i<n;i++){ x^=a[i]; x*=1099511628211ULL; } return x; }
static int bitlen(u64 x){ return x?64-__builtin_clzll(x):0; }
static void growto(u64**p,u64*cap,u64 need){ if(need<*cap) return; u64 c=*cap?*cap:1024; while(c<=need) c*=2; *p=realloc(*p,c*8); if(!*p){fprintf(stderr,"oom\n");exit(2);} *cap=c; }
static void init(u64 target){ memset(&h,0,sizeof h); h.magic=0x4A1F1A6EULL; h.target=target; h.best_def=~0ULL; growto(&L,&capL,16); growto(&R,&capR,16); R[0]=1; h.nr=1; }
static u64 cells(void){ u64 t=h.sw?0:h.a+h.m; for(u64 i=0;i<h.nl;i++)t+=L[i]; for(u64 i=0;i<h.nr;i++)t+=R[i]; return t; }
// K steps; returns 1 on halt, 2 on fallback (frame handed to the block map), 0 otherwise
static int run(u64 K){
  u64 n=h.n, end=n+K, a=h.a, m=h.m, nl=h.nl, nr=h.nr; int sw=(int)h.sw, res=0; int inchain=(int)h.inchain;
  if(end>h.target) end=h.target;
  while(n<end){
    if(nl+4>=capL) growto(&L,&capL,nl+4);
    if(nr+4>=capR) growto(&R,&capR,nr+4);
    n++;
    if(sw){                               // nxtS
      if(nr==1 && R[0]>=1){ LOG(0);  a = nl? L[--nl]:0; m=R[0]-1; R[0]=1; sw=0; }
      else if(nr>=2 && R[nr-1]>=1 && R[nr-2]==0){ LOG(1);  L[nl++]=R[nr-1]+1; nr-=2; }
      else { res=2; break; }
      continue;
    }
    // statistics on the frame before the step (as py/halving.py run)
    if(m==1 && nl==0 && a>=1){
      if(!inchain){ u64 u=a+2; h.chains++; int v=__builtin_ctzll(u); if((u64)v>h.maxv) h.maxv=v; if(u>h.maxu) h.maxu=u;
        if((u&(u-1))==0) h.pow2++;
        h.expect += 1.0/((double)u*0.6931471805599453);
        int bl=bitlen(u), d=bitlen(u>>v)-1; h.hist[bl][d]++;
        if(bl>=16 && ((u64)d<h.best_def || ((u64)d==h.best_def && (u64)bl>h.best_bits))){ h.best_def=d; h.best_n=n; h.best_u=u; h.best_bits=bl; } }
      inchain=1;
    }
    if(m==0) inchain=0;
    if(a==0 && nl) h.nonwall_a0++;
    if(m>=2){ LOG(2);  u64 k=m>>1; a+=k; m-=2*k; if(nr) R[nr-1]+=k; else R[nr++]=k; }
    else if(m==1){
      if(a>=1){ LOG(3);  u64 na= nl? L[--nl]:0; m=a-1; a=na; R[nr++]=0; R[nr++]=1; }
      else if(nl==0 || L[nl-1]==0){ res=1; break; }
      else { res=2; break; }
    } else {                              // nxt0
      u64 r0= nr? R[nr-1]:0, r1= nr>=2? R[nr-2]:0, r2= nr>=3? R[nr-3]:0;
      if(nr==1 && r0==1){ LOG(4);  m=a+2; a= nl? L[--nl]:0; R[0]=1; }
      else if(nr==1 && r0==2){ LOG(5);  a+=4; m=0; R[0]=1; }
      else if(nr==1 && r0>=3){ LOG(6);  a+=4; m=r0-2; R[0]=1; }
      else if(nr>=2 && r0==1 && r1==0){ LOG(7);  m=a+2; a= nl? L[--nl]:0; nr-=2; R[nr++]=1; }
      else if(nr>=2 && r0>=2 && r1==0){ LOG(8);  L[nl++]=a+4; L[nl++]=r0; nr-=2; sw=1; }
      else if(nr>=3 && r0>=2 && r1>=1 && r2==0){ LOG(9);  L[nl++]=a+4; L[nl++]=r0-2; L[nl++]=r1+2; nr-=3; sw=1; }
      else if(nr==2 && r0>=2 && r1>=1){ LOG(10);  L[nl++]=a+4; a=r0-2; m=r1; nr=0; R[nr++]=1; }
      else { res=2; break; }
    }
  }
  h.n=n; h.a=a; h.m=m; h.nl=nl; h.nr=nr; h.sw=sw; h.inchain=inchain;
  if(nl>h.maxlist) h.maxlist=nl; if(nr>h.maxlist) h.maxlist=nr;
  if(res==1) h.halted=1; if(res==2) h.fb=1;
  return res;
}
static void progline(FILE*f){
  fprintf(f,"map step %llu: cells in blocks %llu; wall chains %llu (largest start u %llu, most halvings %llu, from a power of two %llu, expected by chance %.3f); a = 0 away from the wall %llu\n",
    (unsigned long long)h.n,(unsigned long long)cells(),(unsigned long long)h.chains,(unsigned long long)h.maxu,(unsigned long long)h.maxv,(unsigned long long)h.pow2,h.expect,(unsigned long long)h.nonwall_a0);
}
static char ckdir[4096];
static void wfile(const char*name,const void*d,size_t len){ char p[4300],t[4400]; snprintf(p,sizeof p,"%s/%s",ckdir,name); snprintf(t,sizeof t,"%s.tmp",p);
  FILE*f=fopen(t,"wb"); if(!f){perror(t);exit(2);} if(len&&fwrite(d,1,len,f)!=len){perror("write");exit(2);} fflush(f); fsync(fileno(f)); fclose(f); if(rename(t,p)){perror("rename");exit(2);} }
static void save(void){
  h.hash=fnv(R,h.nr,fnv(L,h.nl,1469598103934665603ULL));
  size_t len=sizeof h+8*(h.nl+h.nr); char*b=malloc(len); memcpy(b,&h,sizeof h); memcpy(b+sizeof h,L,8*h.nl); memcpy(b+sizeof h+8*h.nl,R,8*h.nr); wfile("hv.bin",b,len); free(b);
  char*s=malloc(1<<20); size_t o=0;
  o+=sprintf(s+o,"{\"machine\": \"1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC\", \"map_steps\": %llu, \"target\": %llu, \"halted\": %llu, \"fallback\": %llu, \"cells\": %llu, \"lists\": [%llu, %llu], \"max_list\": %llu, \"frame\": \"%s\", \"wall_chains\": %llu, \"largest_u\": %llu, \"most_halvings\": %llu, \"from_power_of_two\": %llu, \"expected_by_chance\": %.6f, \"nonwall_a0\": %llu, \"closest\": {\"deficit\": %lld, \"at\": %llu, \"u\": %llu, \"bits\": %llu}, \"hist\": [",
    (unsigned long long)h.n,(unsigned long long)h.target,(unsigned long long)h.halted,(unsigned long long)h.fb,(unsigned long long)cells(),(unsigned long long)h.nl,(unsigned long long)h.nr,(unsigned long long)h.maxlist,h.sw?"sw":"hv",
    (unsigned long long)h.chains,(unsigned long long)h.maxu,(unsigned long long)h.maxv,(unsigned long long)h.pow2,h.expect,(unsigned long long)h.nonwall_a0,
    h.best_def==~0ULL?-1LL:(long long)h.best_def,(unsigned long long)h.best_n,(unsigned long long)h.best_u,(unsigned long long)h.best_bits);
  int first=1; for(int i=0;i<NH;i++)for(int j=0;j<NH;j++) if(h.hist[i][j]){ o+=sprintf(s+o,"%s[%d,%d,%llu]",first?"":",",i,j,(unsigned long long)h.hist[i][j]); first=0; }
  o+=sprintf(s+o,"]}\n"); wfile("summary.json",s,o);
  o=sprintf(s,"n=%.4g/%.0e cells=%.4g chains=%llu pow2=%llu exp=%.3f d*=%lld%s%s h=%016llx\n",(double)h.n,(double)h.target,(double)cells(),(unsigned long long)h.chains,(unsigned long long)h.pow2,h.expect,
    h.best_def==~0ULL?-1LL:(long long)h.best_def,h.halted?" HALT":"",h.fb?" FALLBACK":"",(unsigned long long)h.hash); wfile("PROGRESS",s,o); free(s);
  wfile("COMMIT","1\n",2);
}
static int load(void){ char p[4300]; snprintf(p,sizeof p,"%s/hv.bin",ckdir); FILE*f=fopen(p,"rb"); if(!f) return 0;
  if(fread(&h,sizeof h,1,f)!=1||h.magic!=0x4A1F1A6EULL){fprintf(stderr,"bad header\n");exit(3);}
  L=R=NULL; capL=capR=0; growto(&L,&capL,h.nl+16); growto(&R,&capR,h.nr+16);
  if(fread(L,8,h.nl,f)!=h.nl||fread(R,8,h.nr,f)!=h.nr){fprintf(stderr,"short\n");exit(3);} fclose(f);
  if(fnv(R,h.nr,fnv(L,h.nl,1469598103934665603ULL))!=h.hash){fprintf(stderr,"hash mismatch\n");exit(3);}
  return 1; }
static volatile sig_atomic_t stop=0; static void onterm(int s){(void)s;stop=1;}
int main(int argc,char**argv){
  if(argc>=3&&!strcmp(argv[1],"plain")){ u64 N=(u64)atof(argv[2]); lg=fopen("hvlog.bin","wb"); init(N); u64 step=N/10?N/10:1;
    while(h.n<N){ u64 nx=(h.n/step+1)*step; int r=run(nx-h.n); if(r==1){ printf("map step %llu: HALT\n",(unsigned long long)h.n); return 0; } if(r==2){ printf("map step %llu: handed to the block map\n",(unsigned long long)h.n); return 0; } progline(stdout); }
    fclose(lg); printf("no halt, no fallback\n"); return 0; }
  const char*e=getenv("LR_CKPT"); snprintf(ckdir,sizeof ckdir,"%s",e?e:"ck");
  if(argc>=2&&!strcmp(argv[1],"check")){ if(load()){ fprintf(stderr,"ok n=%llu cells=%llu\n",(unsigned long long)h.n,(unsigned long long)cells()); } return 0; }
  if(argc<3||strcmp(argv[1],"run")){ fprintf(stderr,"usage\n"); return 1; }
  if(!e){ char c[4200]; snprintf(c,sizeof c,"mkdir -p %s",ckdir); if(system(c)){} }
  signal(SIGTERM,onterm); signal(SIGINT,onterm);
  if(!load()) init(0); h.target=(u64)atof(argv[2]);
  time_t last=time(NULL);
  while(!stop && !h.halted && !h.fb && h.n<h.target){
    int r=run(50000000);
    if(r){ save(); fprintf(stderr,"%s at map step %llu\n",r==1?"HALT":"FALLBACK",(unsigned long long)h.n); return 0; }
    if(time(NULL)-last>=240){ save(); last=time(NULL); }
  }
  save(); return stop?3:0;
}
