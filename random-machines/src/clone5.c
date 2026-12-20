
// Clone test of the conditional local bound. Run a halt-free machine with lazy revelation until it has used X0 of
// its table (still exploring). At that time s the past is fixed: tape, revealed transitions, state, position.
// Then re-run the next n steps K times, each with fresh random values for transitions not yet revealed
// (an undo log restores the past after each clone). Per past: sqrt(n)*max_j P(D=j), sqrt(n)*E[4^-v], sqrt(n)*E[2^-d],
// sqrt(n)*E[2^-v * 2^-d/2], with D the displacement, v the depth below the start, d as in term A (right edge; left by mirror).
// Pasts are taken at successive checkpoints of several machines; gamma (distance to the tape edge) is recorded.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
long N; uint8_t *rev,*wr,*mv; int32_t *nx; uint8_t *tape; long ORG;
long *ulog_cell; uint8_t *ulog_val; long nul; long *rlog; long nrl;
static inline void reveal(long i,int track){ uint64_t r=below(4*(uint64_t)N); wr[i]=r&1; mv[i]=(r>>1)&1; nx[i]=(int32_t)(r>>2); rev[i]=1; if(track) rlog[nrl++]=i; }
int main(int argc,char**argv){
  N=atol(argv[1]); long M=atol(argv[2]); double X0=atof(argv[3]); long K=atol(argv[4]); long n=atol(argv[5]); int npast=atoi(argv[6]); rs=atol(argv[7])*131+5; int edge=argc>8?atoi(argv[8]):0;
  long TMAX=50000000; ORG=TMAX+n+8; tape=calloc(2*ORG+16,1);
  rev=calloc(2*N,1); wr=malloc(2*N); mv=malloc(2*N); nx=malloc(8*N);
  ulog_cell=malloc(8*(n+2)); ulog_val=malloc(n+2); rlog=malloc(8*(n+2));
  long *cnt=calloc(2*n+3,8);
  for(long m=0;m<M;m++){
    memset(rev,0,2*N); long nused=0,pos=0,lo=0,hi=0,t; int st=0; long sf=0; int taken=0; double nextx=X0;
    for(t=0;t<TMAX;t++){
      if(nused>=nextx*2*N && taken<npast && (!edge || hi-pos<=1 || pos-lo<=1)){
        // ---- clone experiment at this past ----
        long gR=hi-pos, gL=pos-lo; double sL1=0,sL2=0,nL=0,mxL=0, sNew[4]={0,0,0,0}, sD=0, sNM[2]={0,0}, sfresh=0, smin_fresh=1e18, smax[2]={0,0}, s4v[2]={0,0}, s2d[2]={0,0}, sF[2]={0,0};
        memset(cnt,0,8*(2*n+3));
        for(long k=0;k<K;k++){
          long p=pos; int s=st; nul=0; nrl=0; long mn=0,mx=0; long path_min_after=0; 
          // track running values for both sides: right side uses (v from below, d from window max), left mirrored
          long wmax=0,wmin=0; long *pp=NULL;
          static long buf[200005]; static char cop[200005]; buf[0]=0;
          for(long j=0;j<n;j++){
            long cidx=ORG+p; int sym=tape[cidx]; long i=2L*s+sym; int wasrev=rev[i]; if(!rev[i]) reveal(i,1); cop[j]=wasrev;
            if(tape[cidx]!=wr[i]){ ulog_cell[nul]=cidx; ulog_val[nul]=tape[cidx]; nul++; tape[cidx]=wr[i]; }
            p+= mv[i]?1:-1; s=nx[i]; buf[j+1]=p-pos;
          }
          long D=buf[n]; cnt[D+n+1]++; { long j=0; while(j<n && !cop[j]) j++; if(j>0 && j<n){ long L=0; while(j<n && cop[j]){L++;j++;} if(j<n){ sL1+=L; sL2+=(double)L*L; nL++; if(L>mxL)mxL=L; } } } sD+=D; { int a10=0,a50=0,b10=0,b50=0; for(long j=1;j<=n && j<=50;j++){ if(buf[j]>gR){ if(j<=10)a10=1; a50=1;} if(-buf[j]>gL){ if(j<=10)b10=1; b50=1;} } sNew[0]+=a10; sNew[1]+=a50; sNew[2]+=b10; sNew[3]+=b50; } { long mx=0,mn=0; for(long j=0;j<=n;j++){ if(buf[j]>mx)mx=buf[j]; if(buf[j]<mn)mn=buf[j]; if(mx-buf[j]<=1) sNM[0]++; if(buf[j]-mn<=1) sNM[1]++; } } sfresh+=nrl; if(nrl<smin_fresh) smin_fresh=nrl;
          for(int side=0;side<2;side++){ long sg=side?-1:1; long mnv=0,mxe=-(1L<<40);
            for(long j=0;j<=n;j++){ long y=sg*buf[j]; if(y<mnv) mnv=y; if(j<n){ long e=y-sg*buf[n]; if(e>mxe) mxe=e; } }
            long v=-mnv, d=mxe+1; if(d<0) d=0; s4v[side]+=pow(4.0,-(double)v); s2d[side]+=pow(2.0,-(double)d); sF[side]+=pow(2.0,-(double)v-d/2.0); }
          for(long u=nul-1;u>=0;u--) tape[ulog_cell[u]]=ulog_val[u];
          for(long u=0;u<nrl;u++) rev[rlog[u]]=0;
        }
        long best=0; for(long q=0;q<2*n+3;q++) if(cnt[q]>best) best=cnt[q];
        double rn=sqrt((double)n);
        // right side uses gamma=gR (head distance to right edge), left side gL
        printf("P %ld %ld %ld %.4f %.4f %.4f %.4f %.4f %.4f %.4f %.4f %.0f %ld %.4f %.4f %.4f %.4f %.4f %.4f %.4f %.4f %.4f %.0f %.0f\n", m, gR, gL, rn*best/(double)K,
               rn*s4v[0]/K, rn*s2d[0]/K, rn*sF[0]/K, rn*s4v[1]/K, rn*s2d[1]/K, rn*sF[1]/K, sfresh/K/n, smin_fresh, sf, sD/K/rn, sNM[0]/K/rn, sNM[1]/K/rn, sNew[0]/K, sNew[1]/K, sNew[2]/K, sNew[3]/K, nL?sL1/nL:-1, nL?sL2/nL:-1, nL, mxL);
        fflush(stdout); taken++; nextx+=0.002;
      }
      if(taken>=npast) break;
      long cidx=ORG+pos; int sym=tape[cidx]; long i=2L*st+sym;
      if(!rev[i]){ reveal(i,0); nused++; sf=0; } else sf++;
      tape[cidx]=wr[i]; pos+= mv[i]?1:-1; st=nx[i]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(sf>50*N+20000) break;
    }
    for(long cc=lo-n-2;cc<=hi+n+2;cc++) tape[ORG+cc]=0;
  }
}