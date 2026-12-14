/* plant10.c: c/trips.c with one planted bulk 10 defect (14 December 2026).
   INJK=k INJF=f ./plant10 N 0 [REPORT]: at the start of trip k, find the first word boundary at or after lo + f*(hi-lo)
   (a 0 with 1 1 1 before it and 1 1 after it) and insert the two cells "1 0" after that 0, shifting everything to its right
   two cells; then go on as trips.c (trips with a lone 1 are run on the machine's own table, so HALT is a halt of the machine
   on the planted tape). QUIET=1 drops the ISO lines; LASTISO is the last trip with a lone 1 (the defect's death).
   Mode 1 validates every automaton trip against the machine, as in trips.c. */
/* Round trips of 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB as a cellular automaton (lean/Trip.lean, `trip`).

   A trip starts when the head first stands on a new leftmost cell (state A, blank). Let Q be the first cell with
   c[Q] = c[Q+1] = 0. If the stretch up to Q has no isolated 1 (0 1 0), Trip.lean proves the trip: cells lo..Q become
   c'[p] = 1 ^ c[p] ^ c[p+3] (with a virtual 1 1 0 after Q), c[Q+1] becomes 1, the head ends at lo-1 in A, after
   4(Q-lo) - 6z + 15 steps (z = zeros in lo..Q+1). Such trips are done here with 64-bit word operations; every other
   trip (an isolated 1 before Q, i.e. the right sweep's token mode, the trips that reach the right end, and the
   three-step trips where Q = lo) is run on the machine's own table, cell by cell.

   usage: ./trips NTRIPS MODE [REPORT]
     MODE 0: fast.  MODE 1: also run every CA trip on the machine and compare the whole tape (validation).
   Prints ISO for every trip with an isolated 1 before Q (token mode, where a halt would happen), PRE for every trip
   whose turn point ends an all-y segment (zeros every 3 cells) with a 3-cell wall (111) on its left, which is how
   every bulk 10 defect of the run was born, and a status line every REPORT trips.  A halt would print HALT.
   With the environment variable TL=n it also prints the last n cells (TL trip hi cells, n up to 20,000) whenever they change
   (input for py/rend_cycle.py). With SEG=n it samples, every n trips, each segment (a maximal run of 0s whose gaps
   are multiples of 3) between lo+40 and 12,000 cells from the right end, and reports per size class the fewest
   x words (gaps other than 3) any sampled segment had: 0 would be an all-y segment.
   With TA=a TB=b it prints, for each trip k in [a, b) done by the automaton, a line `T k Q-lo hi-Q gap lo`, where gap
   is the distance between the 0s on both sides of the turn after it (the new wall is R_K with gap 3K+1); input for
   py/wall_resets.py.
   With PD=1 it measures the Pascal depth of the segment ending at every turn (see rseg and py/pascal_depth.py). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int W[6][2],D[6][2],S[6][2];
static long NB; static u64 *t,*t2;
#define GET(a,p) ((int)(((a)[(p)>>6]>>((p)&63))&1))
#define SET(a,p,v) do{ if(v) (a)[(p)>>6]|=1ULL<<((p)&63); else (a)[(p)>>6]&=~(1ULL<<((p)&63)); }while(0)
static long lo,hi,steps;
/* the machine from the head at lo in A until it first stands on lo-1; 0 if it halts */
static int runtrip(u64*a,long *nsteps,long *mxout){
  long p=lo; int s=0; long n=0; long mx=p;
  for(;;){ int r=GET(a,p); if(S[s][r]<0){*nsteps=n;return 0;} SET(a,p,W[s][r]); int d=D[s][r]; s=S[s][r]; p+=d; n++;
    if(p>mx)mx=p;
    if(p<lo){ if(s!=0){fprintf(stderr,"state %d at new left cell\n",s);exit(1);} *nsteps=n; *mxout=mx; return 1;} }
}
static long firstQ(u64*a,long from,long to){
  for(long w=from>>6; (w<<6)<to; w++){
    u64 m=~a[w] & ~((a[w]>>1)|(a[w+1]<<63));
    if(w==(from>>6)) m&= ~0ULL<<(from&63);
    if(m){ long p=(w<<6)+__builtin_ctzll(m); return p<to?p:-1; }
  }
  return -1;
}
static long firstIso(u64*a,long from,long to){
  for(long w=from>>6; (w<<6)<=to; w++){
    u64 c=a[w], l=(a[w]<<1)|(w?a[w-1]>>63:0), r=(a[w]>>1)|(a[w+1]<<63);
    u64 m=c&~l&~r; if(w==(from>>6)) m&= ~0ULL<<(from&63);
    if(m){ long p=(w<<6)+__builtin_ctzll(m); return p<=to?p:-1; }
  }
  return -1;
}
static void ca(u64*a,long Q){
  long A=lo-2, B=Q-3;
  int vq1=1^GET(a,Q-1)^GET(a,Q+2);
  long wa=A>>6, wb=B>>6;
  for(long w=wa; w<=wb; w++){
    u64 nv=~(a[w]^((a[w]>>3)|(a[w+1]<<61)));
    u64 m=~0ULL; if(w==wa) m&=~0ULL<<(A&63); if(w==wb) m&= (B&63)==63?~0ULL:((1ULL<<((B&63)+1))-1);
    a[w]=(a[w]&~m)|(nv&m);
  }
  SET(a,Q-2,1); SET(a,Q-1,vq1); SET(a,Q,1); SET(a,Q+1,1);
}
static long zeros(u64*a,long a0,long a1){ long z=0,p=a0; for(;p<=a1&&(p&63);p++) z+=!GET(a,p);
  for(;p+63<=a1;p+=64) z+=64-__builtin_popcountll(a[p>>6]);
  for(;p<=a1;p++) z+=!GET(a,p);
  return z; }
static long hist[80]; static long minmarg=1L<<60, minmargk=0, minmarglen=0, minmargdepth=0, nseg=0;
static int pdepth_c(unsigned char*T,long n){ /* T modified */
  for(long k=1;k<n;k++){ if(T[k]){ if((k&(k-1))==0){ for(long i=k;i<n;i++) T[i]^=T[i-k]; } else return (int)k; } }
  return (int)n; }
static unsigned char *TB; static long TBcap;
/* PD=1: Pascal depth (py/pascal_depth.py) of the segment that ends at each turn Q, read from Q leftwards.
   PDCUT=n (default 12000): only turns more than n cells from the right end enter the histogram and the margin.
   PDALL=1: print FULL for every turn whose segment (4 words or more) has full depth, at any distance. */
static void rseg(u64*a,long Q,long k){
  /* left segment of the turn: zeros of class Q%3 from Q leftwards (Q is its top zero) */
  long bot=Q,p;
  for(p=Q-1;p>lo;p--) if(!GET(a,p)){ if((Q-p)%3==0) bot=p; else break; }
  long n=(Q-bot)/3+1; if(n>TBcap){TBcap=2*n+16;TB=realloc(TB,TBcap);}
  long W=n<200?n:200;
  for(long j=0;j<W;j++) TB[j]=!GET(a,Q-3*j);
  int d=pdepth_c(TB,W); if(d==W && W<n){ for(long j=0;j<n;j++) TB[j]=!GET(a,Q-3*j); d=pdepth_c(TB,n); }
  if(getenv("PDALL") && n-d<=0 && n>3) printf("FULL trip %ld len %ld depth %ld hi-Q %ld\n",k,n,(long)d,hi-Q);
  if(hi-Q>(getenv("PDCUT")?atol(getenv("PDCUT")):12000)){ nseg++; hist[d<79?d:79]++; if(n-d<minmarg){minmarg=n-d;minmargk=k;minmarglen=n;minmargdepth=d;} }
}
int main(int argc,char**argv){
  const char*T="1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB";
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*g=T+7*i+3*r; if(g[0]=='-'){S[i][r]=-1;continue;} W[i][r]=g[0]-'0';D[i][r]=g[1]=='R'?1:-1;S[i][r]=g[2]-'A';}
  if(argc<3){fprintf(stderr,"usage: %s NTRIPS MODE [REPORT]\n",argv[0]);return 1;}
  long ntrips=atol(argv[1]); int mode=atoi(argv[2]); long rep=argc>3?atol(argv[3]):1000000;
  NB=(ntrips/32)+(1L<<16); /* words: two cells of room per trip on each side */
  t=calloc(NB,8); t2=mode?calloc(NB,8):0; if(!t||(mode&&!t2)){fprintf(stderr,"no memory\n");return 1;}
  long st=(NB<<6)/2; lo=hi=st;
  { long p=st; int s=0; for(;;){ int r=GET(t,p); SET(t,p,W[s][r]); int d=D[s][r]; s=S[s][r]; p+=d; steps++; if(p>hi)hi=p; if(p<lo){lo=p;break;} } }
  long tl=getenv("TL")?atol(getenv("TL")):0; static char tlcur[20096],tlprev[20096]; if(tl>20000) tl=20000;
  long segev=getenv("SEG")?atol(getenv("SEG")):0; long minx[4]={1L<<60,1L<<60,1L<<60,1L<<60},minat[4]={0},minsz[4]={0};
  long tA=getenv("TA")?atol(getenv("TA")):0, tB=getenv("TB")?atol(getenv("TB")):0;
  long nca=0,ntm=0,niso=0,npre=0,bad=0; long injk=getenv("INJK")?atol(getenv("INJK")):-1; double injf=getenv("INJF")?atof(getenv("INJF")):0.5; long injpos=0, lastiso=-1;
  for(long k=0;k<ntrips;k++){
    if(k==injk){ /* insert "1 0" right after the 0 at position injp chosen at fraction injf of the bulk */
      long p=lo+(long)(injf*(hi-lo)); long tries=0;
      for(;;p++,tries++){ if(tries>100000){printf("NOPLACE\n");return 0;}
        /* word boundary: 0 at p, then 1 1 ? and previous two cells 1 1 */
        if(!GET(t,p)&&GET(t,p-1)&&GET(t,p-2)&&GET(t,p+1)&&GET(t,p+2)&&GET(t,p-3)) break; }
      for(long q=hi+2;q>=p+3;q--) SET(t,q,GET(t,q-2));
      SET(t,p+1,1); SET(t,p+2,0); hi+=2; injpos=p; printf("INJ trip %ld at lo+%ld, %ld from the right end\n",k,p-lo,hi-p);
    }
    long Q=firstQ(t,lo,(NB<<6)-128);
    int useca=(Q-lo>=8) && Q>=0 && Q+3<hi; long iso=-1;
    if(useca){ iso=firstIso(t,lo+2,Q+1); if(iso>=0){ useca=0; niso++;
        lastiso=k; if(!getenv("QUIET")) printf("ISO trip %ld step %ld: isolated 1 at lo+%ld, %ld cells before the turn, %ld from the right end\n",k,steps,iso-lo,Q-iso,hi-iso);} }
    if(useca){
      /* the segment ending at Q: zeros at Q, Q-3, ... back to the first zero of another residue */
      long p,last=Q; int ally=1;
      for(p=Q-1;p>lo;p--) if(!GET(t,p)){ if((Q-p)%3==0){ if(last-p!=3) ally=0; last=p; } else break; }
      if(ally && last-p==4 && p>lo+20){ npre++; printf("PRE trip %ld step %ld: all-y segment of %ld words ends at the turn, 111 wall on its left, %ld cells from the right end\n",k,steps,(Q-last)/3+1,hi-Q); }
      if(getenv("PD")) rseg(t,Q,k);
      long z=zeros(t,lo,Q+1);
      if(mode){ long w0=(lo-64)>>6, w1=(Q+256)>>6; memcpy(t2+w0,t+w0,8*(w1-w0)); }
      ca(t,Q); nca++;
      if(k>=tA && k<tB){ long a=Q; while(GET(t,a)) a--; long b=Q+1; while(GET(t,b)) b++; printf("T %ld %ld %ld %ld %ld\n",k,Q-lo,hi-Q,b-a,lo); }
      if(mode){ long ns,mx; if(!runtrip(t2,&ns,&mx)){printf("HALT in validation\n");return 0;}
        if(ns!=4*(Q-lo)-6*z+15){ bad++; printf("STEPCOUNT trip %ld\n",k);} 
        long w0=(lo-64)>>6, w1=(Q+256)>>6; if(memcmp(t2+w0,t+w0,8*(w1-w0))){ bad++; printf("MISMATCH trip %ld\n",k);} }
      steps+=4*(Q-lo)-6*z+15;
    } else {
      long ns,mx; if(!runtrip(t,&ns,&mx)){ printf("HALT at trip %ld step %ld\n",k,steps+ns); return 0; }
      steps+=ns; ntm++; if(mx>hi)hi=mx;
      if(mode){ long w0=(lo-64)>>6, w1=(mx+256)>>6; memcpy(t2+w0,t+w0,8*(w1-w0)); }
    }
    if(tl>0){ long Qn=useca?Q:hi; if(Qn>=hi-tl-1){ char *cur=tlcur; for(long p=hi-tl+1;p<=hi;p++) cur[p-(hi-tl+1)]='0'+GET(t,p); cur[tl]=0;
        if(strcmp(cur,tlprev)){ printf("TL %ld %ld %s\n",k,hi,cur); strcpy(tlprev,cur);} } }
    if(segev && (k+1)%segev==0){
      /* segments: maximal runs of 0s whose gaps are multiples of 3; for each, count gaps != 3 (x words) */
      long prevz=-1, nz=0, nx=0, first=-1;
      for(long p=lo+40;p<=hi-12000;p++) if(!GET(t,p)){
        if(prevz>=0 && (p-prevz)%3==0){ nz++; if(p-prevz!=3) nx++; }
        else { if(prevz>=0 && first>=0){ int b=nz>=1000?3:nz>=100?2:nz>=10?1:0; if(nx<minx[b]){minx[b]=nx; minat[b]=k; minsz[b]=nz;} }
               first=p; nz=1; nx=0; }
        prevz=p; }
      if((k+1)%(segev*100)==0){ printf("SEG trip %ld:",k+1); for(int b=0;b<4;b++) printf(" [%s: min x words %ld (size %ld, trip %ld)]",b==0?"<10":b==1?"10-99":b==2?"100-999":">=1000",minx[b],minsz[b],minat[b]); printf("\n"); fflush(stdout);} }
    lo=lo-1;
    if(lo<128||hi>(NB<<6)-256){fprintf(stderr,"tape full\n");return 1;}
    if((k+1)%rep==0){ printf("trips %ld steps %ld width %ld: %ld by the CA, %ld on the machine, %ld ISO, %ld PRE, %ld mismatches\n",k+1,steps,hi-lo,nca,ntm,niso,npre,bad); fflush(stdout);}
  }
  if(getenv("PD")){ printf("PD turns %ld, min margin %ld (len %ld depth %ld trip %ld)\nhist",nseg,minmarg,minmarglen,minmargdepth,minmargk); for(int i=0;i<80;i++) if(hist[i]) printf(" %d:%ld",i,hist[i]); printf("\n"); }
  printf("LASTISO %ld\n",lastiso); printf("END trips %ld steps %ld: no halt; %ld ISO, %ld PRE, %ld mismatches (mode %d)\n",ntrips,steps,niso,npre,bad,mode);
}
