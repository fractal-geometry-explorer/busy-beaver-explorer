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
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}

static long N; static uint8_t *wr,*mvR,*used,*vis,*tape; static int32_t *nx; static long ORG;
static long *ulog_p; static uint8_t *ulog_v;
static int32_t *succ; static long g_div; static uint32_t *tst; static uint32_t tstamp; static uint64_t salt;
static inline uint64_t mx(uint64_t z){z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
// null model: cells not written during this trial read as random bits
static long trial_rand(int st,long pos,long L){
  tstamp++; long res=-1;
  for(long t=0;t<L;t++){
    int sym = (tst[ORG+pos]==tstamp) ? tape[ORG+pos] : (int)(mx((uint64_t)pos*0x9E37ULL ^ salt)&1);
    long i=2L*st+sym; if(!used[i]){res=t;break;}
    // write into a scratch overlay: reuse tape but remember to restore via log
    if(tst[ORG+pos]!=tstamp){ ulog_p[t]=pos; ulog_v[t]=tape[ORG+pos]; tst[ORG+pos]=tstamp; } else { ulog_p[t]=-1; }
    tape[ORG+pos]=wr[i]; pos+=mvR[i]?1:-1; st=nx[i];
    if(t+1==L){res=-1;}
  }
  return res;
}

// run from state st, head pos, using only used transitions; return steps until an unused
// transition is needed, or -1 if none needed within L steps. Tape restored afterwards.
static int32_t *rhead,*rnext,*rsrc,*dist,*bq;
static long tau_i; static long wsteps[6],wnew[6],wesc_new,wesc_own,wnewtot;
static long T_st, T_new, T_newpart, T_newpart_other, T_ownpart, T_ownpart_other;
static long A[2][6]; static uint32_t *sv; static long *vc; static long R_t[4], R_acc[2][4]; static long F_t[2], F_acc[2][2], F_cnt; static long pc_own_n,pc_own_c,pc_old_n,pc_old_c; static uint32_t wst;
static uint32_t *stamp; static uint32_t curstamp; static long g_distinct, g_disp, g_min, g_max;
static long trial(int st,long pos,long L){
  long nlog=0,res=-1, p0=pos; long prevt=tau_i; curstamp++; wst=0x80000000u+curstamp; T_st=T_new=T_newpart=T_newpart_other=T_ownpart=T_ownpart_other=0; R_t[0]=R_t[1]=R_t[2]=R_t[3]=0; F_t[0]=F_t[1]=0; F_cnt=0; g_distinct=0; g_min=g_max=pos;
  for(long t=0;t<L;t++){
    int sym=tape[ORG+pos]; long i=2L*st+sym;
    { int rep=(sv[st]==curstamp); sv[st]=curstamp; int isnew0=(tst[ORG+pos]!=wst); int part0=!(used[2*st]&&used[2*st+1]);
      if(isnew0){ R_t[rep*2+0]++; if(part0) R_t[rep*2+1]++; if(F_cnt<5 && t>0){ F_cnt++; F_t[0]++; if(part0) F_t[1]++; } } }
    { int isnew=(tst[ORG+pos]!=wst); int part=!(used[2*st]&&used[2*st+1]);
      T_st++; if(isnew){T_new++; if(part){T_newpart++; if(!used[2L*st+sym]) T_newpart_other++;}}
      else if(part){T_ownpart++; if(!used[2L*st+sym]) T_ownpart_other++;} }
    { int w = t<10?0: t<100?1: t<1000?2: t<10000?3: 4; int isnew=(tst[ORG+pos]!=wst);
      wsteps[w]++; if(isnew){wnew[w]++; wnewtot++;}
      if(!used[2L*st+sym]){ if(isnew) wesc_new++; else wesc_own++; } }
    { int partial = !(used[2*st] && used[2*st+1]);
      if(partial){ int own=(tst[ORG+pos]==wst); if(own){pc_own_n++; if(used[i]) pc_own_c++;} else {pc_old_n++; if(used[i]) pc_old_c++;} } }
    if(!used[i]){res=t;g_div++;break;}
    if(prevt>=0 && succ[prevt]!=i) g_div++;
    prevt=i;
    if(stamp[i]!=curstamp){stamp[i]=curstamp;g_distinct++;}
    tst[ORG+pos]=wst;
    if(wr[i]!=sym){ulog_p[nlog]=pos;ulog_v[nlog]=sym;nlog++;tape[ORG+pos]=wr[i];}
    pos+=mvR[i]?1:-1; st=nx[i]; if(pos<g_min)g_min=pos; if(pos>g_max)g_max=pos;
  }
  { int e=(res>=0)?0:1; A[e][0]+=T_st; A[e][1]+=T_new; A[e][2]+=T_newpart; A[e][3]+=T_newpart_other; A[e][4]+=T_ownpart; A[e][5]+=T_ownpart_other; for(int q=0;q<4;q++) R_acc[e][q]+=R_t[q]; F_acc[e][0]+=F_t[0]; F_acc[e][1]+=F_t[1]; }
  g_disp=pos-p0;
  while(nlog>0){nlog--;tape[ORG+ulog_p[nlog]]=ulog_v[nlog];}
  return res;
}

int main(int argc,char**argv){
  N=atol(argv[1]); long M=atol(argv[2]), L=atol(argv[3]); rs=atol(argv[4])*104729+17;
  double xs[]={0.2,0.3,0.35,0.4,0.45,0.5,0.55,0.6}; int NX=8;
  long B=2000*N+100000; ORG=B+L+8;
  tape=calloc(2*ORG+16,1); wr=malloc(2*N); mvR=malloc(2*N); used=malloc(2*N); vis=malloc(N);
  nx=malloc(4*2*N); long *firstv=malloc(sizeof(long)*N);
  ulog_p=malloc(sizeof(long)*L); stamp=calloc(2*N,4); succ=malloc(4*2*N); tst=calloc(2*ORG+16,4); sv=calloc(N,4); vc=calloc(N,sizeof(long)); rhead=malloc(4*N); rnext=malloc(4*2*N); rsrc=malloc(4*2*N); dist=malloc(4*N); bq=malloc(4*N); ulog_v=malloc(L);
  long *ages=malloc(sizeof(long)*N);
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mvR[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(used,0,2*N); memset(vis,0,N); memset(vc,0,N*sizeof(long));
    long nused=0,pos=0,lo=0,hi=0; int st=0; vis[0]=1; firstv[0]=0; int k=0; long sincefresh=0; long lastt=-1;
    for(long t=0;t<B && k<NX;t++){
      vc[st]++;
      int sym=tape[ORG+pos]; long i=2L*st+sym; int fresh=0;
      if(lastt>=0) succ[lastt]=(int32_t)i; lastt=i;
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
        pc_own_n=pc_own_c=pc_old_n=pc_old_c=0; for(int q=0;q<6;q++){wsteps[q]=wnew[q]=0;} wesc_new=wesc_own=wnewtot=0; for(int a=0;a<2;a++)for(int b=0;b<6;b++)A[a][b]=0; for(int a=0;a<2;a++)for(int q=0;q<4;q++)R_acc[a][q]=0; F_acc[0][0]=F_acc[0][1]=F_acc[1][0]=F_acc[1][1]=0;
        long dsum=0, nesc=0, rnull_esum=0, rnull_n=0, rnull_trap=0; tau_i=i;
        for(long r=0;r<N;r++) if(vis[r]){
          nx[i]=(int32_t)r;
          // snapshot region for random-tape trial restore
          long lo2=pos-L-2, hi2=pos+L+2; if(lo2<-ORG+1) lo2=-ORG+1; if(hi2>ORG-1) hi2=ORG-1;
          salt=rnd();
          long e=trial_rand((int)r,pos,2000);
          for(long t=0;t<2000;t++){ if(t>=0 && ulog_p[t]!=-1 && ulog_p[t]>=lo2 && 0) ; }
          if(e<0) rnull_trap++; else {rnull_esum+=e; rnull_n++;}
          // restore: replay log entries in reverse (entries with -1 are skips)
          for(long t=(e<0?1999:e-1);t>=0;t--) if(ulog_p[t]!=-1) tape[ORG+ulog_p[t]]=ulog_v[t];
          g_div=0; long e2=trial((int)r,pos,L);
          if(e2>=0){ dsum+=g_div; nesc++; }
        }
        nx[i]=target;
        printf("E %ld %.3f %ld %ld %ld %ld %ld\n",N,xs[k],dsum,nesc,rnull_esum,rnull_n,rnull_trap);
        printf("P %ld %.3f %ld %ld %ld %ld\n",N,xs[k],pc_own_n,pc_own_c,pc_old_n,pc_old_c);
        { long tot=0,pt=0,ts=0,ps=0;
          for(long j=0;j<2*N;j++) if(used[j] && j!=i){ long v=nx[j]; tot++; if(!(used[2*v]&&used[2*v+1])) pt++; }
          for(long v=0;v<N;v++) if(vis[v]){ ts++; if(!(used[2*v]&&used[2*v+1])) ps++; }
          printf("G %ld %.3f %ld %ld %ld %ld\n",N,xs[k],tot,pt,ts,ps);
          long vt=0,vp=0; for(long v=0;v<N;v++) if(vis[v]){ vt+=vc[v]; if(!(used[2*v]&&used[2*v+1])) vp+=vc[v]; }
          printf("H %ld %.3f %ld %ld\n",N,xs[k],vt,vp);
          double pred_w=0, pred_s=0; long bk[8]={0}, bp[8]={0};
          for(long v=0;v<N;v++) if(vis[v]){ long m=vc[v]; if(m<1)m=1; double q=(m>60)?0:ldexp(1.0,(int)(1-m));
            pred_w+=m*q; pred_s+=q; int b=m==1?0:m==2?1:m==3?2:m<=5?3:m<=10?4:m<=30?5:m<=100?6:7; bk[b]++; if(!(used[2*v]&&used[2*v+1])) bp[b]++; }
          printf("Q %ld %.3f %.1f %.1f",N,xs[k],pred_w,pred_s); for(int b=0;b<8;b++) printf(" %ld %ld",bk[b],bp[b]); printf("\n"); }
        printf("F %ld %.3f %ld %ld %ld %ld\n",N,xs[k],F_acc[0][0],F_acc[0][1],F_acc[1][0],F_acc[1][1]);
        printf("R %ld %.3f",N,xs[k]); for(int a=0;a<2;a++)for(int q=0;q<4;q++)printf(" %ld",R_acc[a][q]); printf("\n");
        printf("S %ld %.3f",N,xs[k]); for(int a=0;a<2;a++)for(int b=0;b<6;b++)printf(" %ld",A[a][b]); printf("\n");
        printf("W %ld %.3f %ld %ld %ld",N,xs[k],wesc_new,wesc_own,wnewtot); for(int q=0;q<5;q++) printf(" %ld %ld",wsteps[q],wnew[q]); printf("\n");
        { // absorbing set: visited states that cannot reach a partially-used visited state via used transitions (tau excluded)
          for(long u=0;u<N;u++){rhead[u]=-1;dist[u]=-1;}
          for(long j=0;j<2*N;j++) if(used[j] && j!=i){ long v=nx[j]; rsrc[j]=j/2; rnext[j]=rhead[v]; rhead[v]=j; }
          long h=0,tl=0, V2=0, part=0;
          for(long u=0;u<N;u++) if(vis[u]){ V2++; int full = used[2*u] && used[2*u+1] && (2*u!=i) && (2*u+1!=i);
              if(!full){ dist[u]=0; bq[tl++]=u; part++; } }
          while(h<tl){ long v=bq[h++]; for(long j=rhead[v];j>=0;j=rnext[j]){ long u=rsrc[j]; if(vis[u] && dist[u]<0){dist[u]=dist[v]+1; bq[tl++]=u;} } }
          long A=0, trapA=0, trapAll=0;
          for(long u=0;u<N;u++) if(vis[u] && dist[u]<0) A++;
          printf("A %ld %.3f %ld %ld %ld\n",N,xs[k],V2,part,A);
        }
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
