/* longcycle MACHINE K SECONDS [MAXTURNS]
 * Looks for a run that repeats at the end of a growing tape, however irregular it looks and however long the period.
 * The tape is two stacks of runs of K-cell blocks (the simulator is tools/msim12/msimc.c).  Now and then both stacks
 * are saved (at turn numbers growing by 1.3).  If at a later turn of the head everything that was read or changed since
 * is there again on top of both stacks (same blocks; counts equal, or at least 4 and not smaller), the run in between
 * can be repeated.  REPEAT is printed when that has happened four times in a row with one period and one growth.
 * Counts are only compared: a hit is a candidate, to be checked.  Otherwise END: the number of turns, and for the last
 * five saves  turn:read/height,read/height  (runs, left and right stack) up to the next save.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128;
typedef struct { uint32_t v; uint64_t n; } run;
static int K, NS; static int W[8][2], D[8][2], S[8][2];
static run *L, *R; static long nl, nr, cap=1<<26; static int full=0;
#define INF (1ULL<<62)
typedef struct { uint8_t res; /*0 far,1 back,2 halt,3 loop*/ uint8_t ns; uint32_t nt, nb; uint32_t steps; } tr;
static tr *T; static uint64_t *TK; /* direct-mapped cache of window rules, key (s,dir,top,behind) */
#define CB 23
static inline uint64_t tkey(int s,int dir,uint32_t top,uint32_t beh){ return (((uint64_t)(s*2+dir)<<(2*K)) | ((uint64_t)top<<K) | beh) + 1; }
static void build(){
  T=calloc(1L<<CB,sizeof(tr)); TK=calloc(1L<<CB,8);
}
static tr one(int s,int dir,uint32_t top,uint32_t beh){{
    int c[64]; /* window cells left to right */
    uint32_t lb = dir? beh: top, rb = dir? top: beh;
    for(int i=0;i<K;i++){ c[i]=(lb>>(K-1-i))&1; c[K+i]=(rb>>(K-1-i))&1; }
    int p = dir? K : K-1; int st=s; uint32_t k=0; tr t={0};
    while(p>=0 && p<2*K){
      if(k>1000000){ t.res=3; break; }
      int y=c[p]; if(S[st][y]<0){ t.res=2; break; }
      c[p]=W[st][y]; p+=D[st][y]; st=S[st][y]; k++;
    }
    if(t.res<2){
      int far = dir? (p>=2*K) : (p<0);
      t.res = far?0:1;
    }
    uint32_t nl_=0,nr_=0; for(int i=0;i<K;i++){ nl_=nl_*2+c[i]; nr_=nr_*2+c[K+i]; }
    t.nt = dir? nr_: nl_; t.nb = dir? nl_: nr_; t.ns=st; t.steps=k;
    return t;
  }
}
static inline tr get(int s,int dir,uint32_t top,uint32_t beh){ uint64_t k=tkey(s,dir,top,beh); uint64_t h=(k*0x9E3779B97F4A7C15ULL)>>(64-CB); if(TK[h]!=k){ T[h]=one(s,dir,top,beh); TK[h]=k; } return T[h]; }
static inline void push(run*S_,long*n,uint32_t v,uint64_t c){ if(*n&&S_[*n-1].v==v&&S_[*n-1].n<INF){S_[*n-1].n+=c;return;} if(*n==cap){full=1;return;} S_[*n].v=v;S_[*n].n=c;(*n)++; }
static inline void pop1(run*S_,long*n){ if(S_[*n-1].n>=INF) return; if(S_[*n-1].n==1)(*n)--; else S_[*n-1].n--; }
static void prbits(uint32_t v){ for(int i=K-1;i>=0;i--) putchar('0'+((v>>i)&1)); }
static void prs(u128 x){ char b[50]; int i=49; b[i]=0; if(!x){putchar('0');return;} while(x){b[--i]='0'+(int)(x%10); x/=10;} fputs(b+i,stdout); }
static void dump(u128 steps,int st,int dir){
  prs(steps); printf(" %c%c", 'A'+st, dir?'>':'<');
  for(long i=0;i<nl;i++){ if(L[i].n>=INF) continue; putchar(' '); prbits(L[i].v); if(L[i].n>1) printf("^%llu",(unsigned long long)L[i].n);}
  printf(" |");
  for(long j=nr-1;j>=0;j--){ if(R[j].n>=INF) continue; putchar(' '); prbits(R[j].v); if(R[j].n>1) printf("^%llu",(unsigned long long)R[j].n);}
  putchar('\n'); fflush(stdout);
}
static void prs(u128 x);
#define BIG 4
#define SV 20000
/* One tracker for both sides: at a turn of the head, everything read since the save must be there again. */
typedef struct { run*sv; long H,m,low; } sd;
static sd Z[2]; static uint64_t ev,evs,nextev=64,lastP; static int cst,conf; static long nd[2]; static int64_t dsum;
static long rl[64][2],Hl[64][2]; static uint64_t el[64]; static int nx; static u128 laststeps;
static void save(int st,u128 steps){ run*S[2]={L,R}; long n[2]={nl,nr}; for(int w=0;w<2;w++){ sd*z=&Z[w]; z->H=n[w]; z->m=n[w]<SV?n[w]:SV; memcpy(z->sv,S[w]+n[w]-z->m,z->m*sizeof(run)); z->low=n[w]; } evs=ev; cst=st; laststeps=steps; }
static int event(int st,u128 steps){ ev++;
  if(evs&&st==cst){ run*S[2]={L,R}; long n[2]={nl,nr}; int64_t d=0; int ok=1,big=0;
    for(int w=0;w<2&&ok;w++){ sd*z=&Z[w]; long r=z->H-z->low; if(r>z->m||r>n[w]||n[w]<z->H||(z->low==0&&n[w]!=z->H)){ok=0;break;}
      run*a=S[w]+n[w]-1,*b=z->sv+z->m-1; for(long i=0;i<r;i++,a--,b--){ if(a->v!=b->v){ok=0;break;} if(a->n!=b->n){ if(b->n<BIG||a->n<b->n){ok=0;break;} big++; d+=a->n-b->n; } } }
    if(ok){ uint64_t P=ev-evs; long e0=n[0]-Z[0].H,e1=n[1]-Z[1].H;
      if(conf&&P==lastP&&d==dsum&&e0==nd[0]&&e1==nd[1]){ if(++conf>=4){ printf("REPEAT period=%llu turns from=%llu read=%ld,%ld runs of %ld,%ld grows=%ld,%ld counts+%lld (%d) step=",(unsigned long long)P,(unsigned long long)evs,Z[0].H-Z[0].low,Z[1].H-Z[1].low,n[0],n[1],e0,e1,(long long)d,big); prs(steps); putchar('\n'); return 1; } }
      else conf=1;
      lastP=P;dsum=d;nd[0]=e0;nd[1]=e1; save(st,steps); return 0; } }
  if(conf&&ev-evs>lastP) conf=0;
  if(ev>=nextev&&!conf){ if(evs&&nx<64){ for(int w=0;w<2;w++){rl[nx][w]=Z[w].H-Z[w].low;Hl[nx][w]=Z[w].H;} el[nx++]=evs; } save(st,steps); nextev=ev+ev/3+1; }
  return 0; }
static void rep(void){ printf(" turns=%llu",(unsigned long long)ev); for(int i=nx>5?nx-5:0;i<nx;i++) printf(" %llu:%ld/%ld,%ld/%ld",(unsigned long long)el[i],rl[i][0],Hl[i][0],rl[i][1],Hl[i][1]); putchar('\n'); }
int main(int argc,char**argv){ Z[0].sv=malloc(SV*sizeof(run)); Z[1].sv=malloc(SV*sizeof(run));
  const char*m=argv[1]; K=atoi(argv[2]); u128 maxs=~(u128)0;
  NS=(strlen(m)+1)/7;
  for(int s=0;s<NS;s++) for(int y=0;y<2;y++){ const char*t=m+7*s+3*y; if(t[2]=='-'){S[s][y]=-1;W[s][y]=0;D[s][y]=0;} else {W[s][y]=t[0]-'0'; D[s][y]=t[1]=='R'?1:-1; S[s][y]=t[2]-'A';}}
  build(); L=malloc(sizeof(run)*cap); R=malloc(sizeof(run)*cap);
  push(L,&nl,0,INF); push(R,&nr,0,INF);
  int st=0, dir=1;
  u128 steps=0; uint64_t ms=0; double wall=atof(argv[3]); uint64_t maxev=argc>4?strtoull(argv[4],0,10):~0ULL; time_t t0=time(0);
  while(steps<maxs){
    if(nl>cap-8||nr>cap-8){ printf("END cap ms=%llu steps=",(unsigned long long)ms); prs(steps); rep(); return 0; }
    ms++; if((ms&0xFFFFF)==0 && difftime(time(0),t0)>wall) break;
    run *F = dir? R:L, *B = dir? L:R; long *nf = dir? &nr:&nl, *nb = dir? &nl:&nr;
    uint32_t top=F[*nf-1].v, beh=B[*nb-1].v; uint64_t cnt=F[*nf-1].n;
    int fresh = (F[*nf-1].n>=INF);
    tr t=get(st,dir,top,beh);
    if(t.res==3){ printf("LOOP "); dump(steps,st,dir); return 0; }
    if(t.res==2){ steps+=t.steps+1; printf("HALT "); dump(steps,t.ns,dir); return 0; }
    steps+=t.steps;
    if(t.res==0){
      pop1(F,nf); pop1(B,nb); if(nl-1<Z[0].low)Z[0].low=nl-1; if(nr-1<Z[1].low)Z[1].low=nr-1; push(B,nb,t.nb,1); push(B,nb,t.nt,1);
      if(t.ns==st && !fresh && cnt>=2){
        tr u=get(st,dir,top,t.nt);
        if(u.res==0 && u.ns==st && u.nt==t.nt){
          uint64_t k=cnt-1;
          /* remove k copies of top from the facing run */
          if(F[*nf-1].v==top && F[*nf-1].n>=k && F[*nf-1].n<INF){ F[*nf-1].n-=k; if(F[*nf-1].n==0) (*nf)--; if(nl-1<Z[0].low)Z[0].low=nl-1; if(nr-1<Z[1].low)Z[1].low=nr-1; }
          else { fprintf(stderr,"bad run\n"); exit(1); }
          pop1(B,nb); push(B,nb,u.nb,k); push(B,nb,u.nt,1); steps+=(u128)k*u.steps;
        }
      }
      st=t.ns;
    } else {
      /* head went back past the behind block: both blocks now on the facing side of the new direction */
      pop1(F,nf); pop1(B,nb); if(nl-1<Z[0].low)Z[0].low=nl-1; if(nr-1<Z[1].low)Z[1].low=nr-1; push(F,nf,t.nt,1); push(F,nf,t.nb,1); st=t.ns; dir=!dir;
    }
    if(t.res==1){ if(event(st*2+dir,steps)) return 0; if(ev>=maxev) break; }
  }
  printf("END ms=%llu steps=",(unsigned long long)ms); prs(steps); rep(); return 0;
}
