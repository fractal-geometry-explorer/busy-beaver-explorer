// Exact conditional mean copied-run length, past by past (no re-run noise).
//
// A halt-free random machine is run with lazy revelation. At a sampled fresh step (state st reads sym at pos, and the
// transition i = (st, sym) has never been used) the past is fixed. The fresh transition then gets a uniform
// (write w, move d, next state s). The copied run that follows is a deterministic function of (w, d, s) and the past:
// from state s at pos+d, follow revealed transitions until an unrevealed one is needed. So
//     m(past) = E[run length | past, run nonempty] = sum_{w,d,s} L(w,d,s) / #{(w,d,s): L >= 1}
// is computed exactly by trying every (w, d) and every state s whose transition for the symbol under the head is
// revealed. The fresh transition i itself counts as revealed during the run, with next state s.
// Runs are cut at CAP steps (a run that reaches CAP is a trap or a very long sweep; counted in ncap).
//
// usage: exactm N machines seed gap P CAP x1 x2 ...
//   at each table share x_k: P pasts, one every `gap` fresh steps; after each, also the next fresh step taken with the
//   head on the edge of the visited tape (kind 1).
// output lines:
//   P N machine kind x t fresh gR gL starts sum100 sum1000 sum10000 sumCAP sumsq1000 maxL ncap p0 m_w0dL m_w0dR m_w1dL m_w1dR
//   (then 18 values sum_s min(L,2^z) and 18 counts #{L >= 2^z}, z = 0..17)
//   H N xk k count      (pooled histogram: runs with length >= 2^k ... over the kind-0 pasts at checkpoint xk)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
long N; uint8_t *rev,*wr,*mv; int32_t *nx; uint8_t *tape; long ORG; int32_t *rlist; long nrev;
long *ucell; uint8_t *uval; long CAP;
static inline long runlen(long s,long p,long *lo,long *hi){
  long nul=0,L=0;
  for(;;){ long c=ORG+p; long i=2*s+tape[c]; if(!rev[i]) break;
    if(tape[c]!=wr[i]){ ucell[nul]=c; uval[nul]=tape[c]; nul++; tape[c]=wr[i]; }
    p+=mv[i]?1:-1; s=nx[i]; L++; if(L>=CAP) break; }
  for(long u=nul-1;u>=0;u--) tape[ucell[u]]=uval[u];
  return L;
}
#define NH 40
int main(int argc,char**argv){
  N=atol(argv[1]); long M=atol(argv[2]); long seed=atol(argv[3]); long gap=atol(argv[4]); int P=atoi(argv[5]); CAP=atol(argv[6]);
  int nxk=argc-7; double xs[64]; for(int k=0;k<nxk;k++) xs[k]=atof(argv[7+k]);
  long TAPEH=400000000L; if(getenv("TAPEHALF")) TAPEH=atol(getenv("TAPEHALF")); ORG=TAPEH+CAP+8; tape=calloc(2*ORG+16,1);
  rev=calloc(2*N,1); wr=malloc(2*N); mv=malloc(2*N); nx=malloc(8*N); rlist=malloc(8*N);
  ucell=malloc(8*(CAP+2)); uval=malloc(CAP+2);
  static double hist[64][NH];
  for(long m=0;m<M;m++){
    rs=(uint64_t)seed*0xD1B54A32D192ED03ULL+(uint64_t)m*0x2545F4914F6CDD1DULL+77; { uint64_t a=rnd(),b=rnd(); rs=a^(b<<1)^((uint64_t)m<<32); } for(int q=0;q<8;q++) rnd();
    memset(rev,0,2*N); nrev=0; long pos=0,lo=0,hi=0,t=0,sf=0; int st=0; int k=0, taken=0; long nextf=(long)(xs[0]*2*N); int wantedge=0;
    while(k<nxk){
      long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym;
      if(!rev[i]){
        int kind=-1;
        if(nrev>=nextf && taken<P){ kind=0; }
        else if(wantedge && (pos==lo||pos==hi)) kind=1;
        if(kind>=0){
          double T2[18]={0},C2[18]={0}; double starts=0,s100=0,s1000=0,s10000=0,scap=0,ssq=0; long maxL=0,ncap=0; double mc[4];
          rev[i]=1; int32_t oldnx=nx[i];
          for(int wd=0;wd<4;wd++){ int w=wd>>1,d=wd&1; wr[i]=w; mv[i]=d; tape[c]=w; long p=pos+(d?1:-1); int b=tape[ORG+p]; double cs=0,cl=0;
            for(long r=0;r<=nrev;r++){ long e=(r<nrev)?rlist[r]:i; if((e&1)!=b) continue; long s=e>>1; nx[i]=(int32_t)s;
              long L=runlen(s,p,0,0); cs++; cl+=L<1000?L:1000;
              s100+=L<100?L:100; s1000+=L<1000?L:1000; s10000+=L<10000?L:10000; scap+=L; { double q=L<1000?L:1000; ssq+=q*q; }
              if(L>maxL)maxL=L; if(L>=CAP)ncap++;
              for(int z=0;z<18;z++){ long cz=1L<<z; T2[z]+=L<cz?L:cz; if(L>=cz) C2[z]++; }
              if(kind==0){ int kk=0; long v=L; while(v>1){v>>=1;kk++;} for(int z=0;z<=kk&&z<NH;z++) hist[k][z]++; }
            }
            starts+=cs; mc[wd]=cs?cl/cs:0; tape[c]=sym; }
          rev[i]=0; nx[i]=oldnx;
          printf("P %ld %ld %d %.5f %ld %ld %ld %ld %.0f %.0f %.0f %.0f %.0f %.0f %ld %ld %.6f %.4f %.4f %.4f %.4f",N,m,kind,nrev/(2.0*N),t,nrev,hi-pos,pos-lo,
                 starts,s100,s1000,s10000,scap,ssq,maxL,ncap,starts/(4.0*N),mc[0],mc[1],mc[2],mc[3]);
          for(int z=0;z<18;z++) printf(" %.0f",T2[z]); for(int z=0;z<18;z++) printf(" %.0f",C2[z]); printf("\n");
          if(kind==0){ taken++; nextf+=gap; wantedge=1; if(taken>=P){ k++; taken=0; if(k<nxk) nextf=(long)(xs[k]*2*N); } }
          else wantedge=0;
        }
        uint64_t r=below(4*(uint64_t)N); wr[i]=r&1; mv[i]=(r>>1)&1; nx[i]=(int32_t)(r>>2); rev[i]=1; rlist[nrev++]=(int32_t)i; sf=0;
      } else sf++;
      tape[c]=wr[i]; pos+=mv[i]?1:-1; st=nx[i]; t++; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(sf>20*N+2000000 || hi>=TAPEH || -lo>=TAPEH){ printf("X %ld %ld stuck_or_tape x=%.5f t=%ld\n",N,m,nrev/(2.0*N),t); break; }
    }
    fflush(stdout);
    for(long cc=lo-CAP-2;cc<=hi+CAP+2;cc++) tape[ORG+cc]=0;
  }
  for(int k=0;k<nxk;k++) for(int z=0;z<NH;z++) if(hist[k][z]>0) printf("H %ld %.4f %d %.0f\n",N,xs[k],z,hist[k][z]);
}
