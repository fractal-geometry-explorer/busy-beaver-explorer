// Stages of the halting chain from a plain row (README, "Timing of the halting chain").  Rows "4 2 D^g1 w1 ... D^gK wK
// D^F T D^1200" with a target word T (env TGT, default "1": a lone 1-wall; "1,1" two touching 1-walls; negative =
// background run).  F is chosen so that the first emission freezes the runner fused with the target (a 0); then the
// run goes on and the furthest stage reached is counted: frozen 2 0, frozen 1 0, frozen 0 0 (checked at emissions),
// or a halt.  usage: ./stage_scan K G1 G [steplimit part nparts]   (env GR=g1max,g2max,... overrides G1, G)
//   gcc -O2 -o stage_scan stage_scan.c && TGT=1 ./stage_scan 3 24 20
// More env (README, "Why the 3/2 map is Collatz-hard"): RND=n draws n random rows per part instead of all of them
// (gaps uniform in 1..GR[i], forms random); BASE=b1,...,bK centres gap i on b_i (range GR[i]); WF=1551.. fixes the
// forms; P3=1 prints every row that reaches a frozen 0 0.  E.g. GR=32,32,32,32 RND=25000 ./stage_scan 4 1 1 400000000 0 4
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
#define N (1<<17)
#define OFF 2000
static unsigned char t[N];
static int put(int q,int k){ for(int i=0;i<k;i++) t[q++]=1; t[q++]=0; return q; }
static int putD(int q,int n){ for(int j=0;j<n;j++){t[q++]=1;t[q++]=1;t[q++]=1;t[q++]=0;} return q; }
static long TG=-1; static int stage; static long stc[4];
// mode 0: run to first emission, return (start cell, block value) of first even block after new runner (encoded)
static long run(int mode,long lim,int*blk){
  int p=OFF+1,s=5,lo=p,cyc=0,nem=0;
  for(long k=0;k<lim;k++){ int x=t[p]; int nx=Nx[s][x]; if(nx<0) return mode?1:-2; t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p;
    if(p<8||p>N-8) return -3;
    if(s==5&&t[p-1]==1){ int ok=1; for(int i=lo-1;i<p-1;i++) if(t[i]){ok=0;break;} if(ok){ cyc++;
      if(mode==1&&TG>0&&nem>0){ int z=0; for(long i=TG-16;i<TG+6;i++) if(!t[i]&&!t[i+1]) {z=1;break;} if(!z) return 0; }
      if(mode==1){ int q=p-1,b0=0; while(t[q]){b0++;q++;} q++; int b1=0,q2=q; while(t[q2]){b1++;q2++;}
        if(b0==4&&b1==2&&cyc>1){ nem++; int pb=-1; int qq=q; int hi=N-8; while(qq<hi){ int b=0; while(t[qq]){b++;qq++;} qq++; if(pb==2&&b==0&&stage<1)stage=1; if(pb==1&&b==0&&stage<2)stage=2; if(pb==0&&b==0&&stage<3)stage=3; if(getenv("DBG")) fprintf(stderr,"%d ",b); pb=b; if(qq>TG+40)break; } if(getenv("DBG")) fprintf(stderr,"| stage %d\n",stage); } }
      int q=p-1,b0=0; while(t[q]){b0++;q++;} q++; int b1=0; while(t[q]){b1++;q++;} q++;
      if(cyc>1&&b0==4&&b1==2&&mode==0){ int hi=N-8; while(q<hi){ int st=q,b=0; while(t[q]){b++;q++;} q++; if(b%2==0){*blk=b; return st+b-OFF;} } return -4; } } } }
  return mode?0:-5; }
int g[8],w[8],K; int TT[8],NT=1;
static int build(int F,int last){ memset(t,0,N); int q=OFF; q=put(q,4); q=put(q,2); for(int i=0;i<K;i++){ q=putD(q,g[i]); q=put(q,w[i]); } int base=q;
  if(F>=0){ q=putD(q,F); for(int j=0;j<NT;j++){ if(TT[j]<0) q=putD(q,-TT[j]); else q=put(q,TT[j]); } } putD(q,1200); return base; }
int main(int argc,char**argv){
  K=atoi(argv[1]); { char*e=getenv("TGT"); if(e){ NT=0; char*p=e; while(*p){ TT[NT++]=strtol(p,&p,10); if(*p==',')p++; } } else { TT[0]=1; NT=1; } } int G1=atoi(argv[2]),G=atoi(argv[3]); long lim=argc>4?atol(argv[4]):30000000;
  int GR[8]; int BS[8]={0}; { char*e=getenv("BASE"); if(e){ char*p=e; for(int i=0;i<K;i++){ BS[i]=strtol(p,&p,10); if(*p==',')p++; } } } for(int i=0;i<K;i++) GR[i]=(i==0?G1:G); { char*e=getenv("GR"); if(e){ char*p=e; for(int i=0;i<K;i++){ GR[i]=strtol(p,&p,10); if(*p==',')p++; } } }
  long rows=0,placed=0,halts=0; long tot=1; for(int i=0;i<K;i++) tot*= GR[i]*(getenv("WF")?1:2);
  int part=argc>6?atoi(argv[5]):0, nparts=argc>6?atoi(argv[6]):1;
  long NS=getenv("RND")?atol(getenv("RND")):0; unsigned long long rs=1234567+part*7919; if(NS) tot=NS*nparts;
  for(long idx=part;idx<tot;idx+=nparts){ long r=idx; if(NS){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; r=(long)(rs>>2); } for(int i=0;i<K;i++){ int m=GR[i]; g[i]=(BS[i]?BS[i]-m/2:1)+r%m; if(g[i]<1){g[i]=1;} r/=m; if(getenv("WF")){ w[i]=(getenv("WF")[i]=='5')?5:1; } else { w[i]=(r%2)?5:1; r/=2; } }
    if(getenv("ROW")){ if(idx) break; char*p=getenv("ROW"); for(int i=0;i<K;i++){ g[i]=strtol(p,&p,10); p++; w[i]=strtol(p,&p,10); if(*p==',')p++; } }
    rows++; int base=build(-1,0); int blk; long S=run(0,lim,&blk); if(S<0) continue; // S = end cell (0) of stopped runner
    long F0=(S+OFF-base)/4; if(getenv("DBG")) fprintf(stderr,"S=%ld F0=%ld\n",S,F0);
    for(long F=F0-2;F<=F0+2;F++){ if(F<0) continue; build(F,1); long E=run(0,lim,&blk); if(getenv("DBG")) fprintf(stderr,"F=%ld E=%ld blk=%d\n",F,E,blk); if(E<0||blk!=0) continue;
      placed++; build(F,1); TG=E+OFF; stage=0; long h=run(1,lim,&blk); TG=-1; stc[stage]++; if(stage>=3&&getenv("P3")){ fprintf(stdout,"S3"); for(int i=0;i<K;i++) fprintf(stdout," %d:%d",g[i],w[i]); fprintf(stdout," F=%ld\n",F);}
      if(h==1){ halts++; printf("HALT"); for(int i=0;i<K;i++) printf(" %d:%d",g[i],w[i]); printf(" F=%ld\n",F); fflush(stdout);} } }
  fprintf(stderr,"stages(none,frozen 2 0,frozen 1 0,frozen 0 0) %ld %ld %ld %ld\n",stc[0],stc[1],stc[2],stc[3]); fprintf(stderr,"rows %ld placed %ld halts %ld\n",rows,placed,halts);
}
