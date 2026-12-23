// Coin-matching anatomy of copied runs (companion to exactm.c; same exact enumeration of all start states).
//
// Deferred decisions: given the trajectory so far (states, moves, symbols read), a transition's write bit is still a
// fair coin unless some cell it wrote has been read since ("exposed"). A copied run started in state s replays
// history from the first use of the transition e = (s, symbol): after using e, history read the symbol beta[e].
// If the run reads the same symbol it FOLLOWS history; otherwise it needs the sibling transition (SWITCH) and stops
// if that one is unrevealed. Each symbol read by a run (after its first step) is classified by the cell:
//   0 self    written earlier in this same run
//   1 hidden  last written by a transition whose write bit has never been read (a fair coin given the trajectory)
//   2 exposed last written by a transition whose write bit is known
//   3 blank   never visited
// For each class: reads, follows, switches that continue, stops. Also the share of run steps taken after a switch.
// Runs that reach CAP (traps and very long sweeps) are left out of the tallies and counted separately.
// usage: coins N machines seed gap P CAP x1 x2 ...     (tape half-width 2^22; meant for N <= 10^6)
// output: C N xk kind class reads follow switch stop      and  S N xk kind runs steps steps_after_switch runs_at_CAP
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
long N; uint8_t *rev,*wr,*mv,*known,*beta; int32_t *nx; uint8_t *tape; int32_t *lastw,*stamp; long ORG; int32_t *rlist; long nrev;
long *ucell; uint8_t *uval; long CAP; int32_t runid=0;
double cnt[64][2][4][4], S[64][2][4];
int main(int argc,char**argv){
  N=atol(argv[1]); long M=atol(argv[2]); long seed=atol(argv[3]); long gap=atol(argv[4]); int P=atoi(argv[5]); CAP=atol(argv[6]);
  int nxk=argc-7; double xs[64]; for(int k=0;k<nxk;k++) xs[k]=atof(argv[7+k]);
  long TAPEH=1L<<22; ORG=TAPEH+CAP+8; tape=calloc(2*ORG+16,1); lastw=malloc(4*(2*ORG+16)); stamp=calloc(2*ORG+16,4);
  rev=calloc(2*N,1); wr=malloc(2*N); mv=malloc(2*N); known=calloc(2*N,1); beta=malloc(2*N); nx=malloc(8*N); rlist=malloc(8*N);
  ucell=malloc(8*(CAP+2)); uval=malloc(CAP+2);
  for(long m=0;m<M;m++){
    rs=(uint64_t)seed*0xD1B54A32D192ED03ULL+(uint64_t)m*0x2545F4914F6CDD1DULL+77; { uint64_t a=rnd(),b=rnd(); rs=a^(b<<1)^((uint64_t)m<<32); } for(int q=0;q<8;q++) rnd();
    memset(rev,0,2*N); memset(known,0,2*N); memset(beta,2,2*N); for(long c=0;c<2*ORG+16;c++) lastw[c]=-1;
    nrev=0; long pos=0,lo=0,hi=0,t=0,sf=0; int st=0; int k=0, taken=0; long nextf=(long)(xs[0]*2*N); int wantedge=0; long prev=-1;
    while(k<nxk){
      long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym;
      if(prev>=0 && beta[prev]==2) beta[prev]=sym;          // symbol history read right after the first use of prev
      if(lastw[c]>=0) known[lastw[c]]=1;                     // this read exposes the writer's bit
      if(!rev[i]){
        int kind=-1;
        if(nrev>=nextf && taken<P) kind=0; else if(wantedge && (pos==lo||pos==hi)) kind=1;
        if(kind>=0){
          rev[i]=1; int32_t oldnx=nx[i]; int32_t oldlw=lastw[c];
          for(int wd=0;wd<4;wd++){ int w=wd>>1,d=wd&1; wr[i]=w; mv[i]=d; tape[c]=w; lastw[c]=(int32_t)i; long p0=pos+(d?1:-1); int b=tape[ORG+p0];
            for(long r=0;r<=nrev;r++){ long e=(r<nrev)?rlist[r]:i; if((e&1)!=b) continue; long s=e>>1; nx[i]=(int32_t)s;
              // run from s at p0
              long nul=0,L=0,p=p0,after=0; int sw=0; long cur=-1; runid++; double lc[4][4]; memset(lc,0,sizeof lc);
              for(;;){ long cc=ORG+p; int rd=tape[cc]; long j=2*s+rd;
                if(cur>=0){ int cls = stamp[cc]==runid?0 : (lastw[cc]<0?3 : (known[lastw[cc]]?2:1));
                  int fol = (cur!=i && beta[cur]==rd);
                  lc[cls][0]++; if(fol) lc[cls][1]++; else if(rev[j]){ lc[cls][2]++; sw=1; } else lc[cls][3]++; }
                if(!rev[j]) break;
                if(tape[cc]!=wr[j]){ ucell[nul]=cc; uval[nul]=tape[cc]; nul++; tape[cc]=wr[j]; }
                stamp[cc]=runid; p+=mv[j]?1:-1; s=nx[j]; cur=j; L++; if(sw) after++; if(L>=CAP) break; }
              for(long u=nul-1;u>=0;u--) tape[ucell[u]]=uval[u];
              if(L<CAP){ S[k][kind][0]++; S[k][kind][1]+=L; S[k][kind][2]+=after; for(int a=0;a<4;a++)for(int b2=0;b2<4;b2++) cnt[k][kind][a][b2]+=lc[a][b2]; } else S[k][kind][3]++;
            }
            tape[c]=sym; }
          rev[i]=0; nx[i]=oldnx; lastw[c]=oldlw;
          if(kind==0){ taken++; nextf+=gap; wantedge=1; if(taken>=P){ k++; taken=0; if(k<nxk) nextf=(long)(xs[k]*2*N); } } else wantedge=0;
          if(k>=nxk) break;
        }
        uint64_t r=below(4*(uint64_t)N); wr[i]=r&1; mv[i]=(r>>1)&1; nx[i]=(int32_t)(r>>2); rev[i]=1; rlist[nrev++]=(int32_t)i; sf=0;
      } else sf++;
      tape[c]=wr[i]; lastw[c]=(int32_t)i; pos+=mv[i]?1:-1; st=nx[i]; prev=i; t++; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(sf>20*N+2000000 || hi>=TAPEH || -lo>=TAPEH) break;
    }
    for(long cc=lo-CAP-2;cc<=hi+CAP+2;cc++) tape[ORG+cc]=0;
  }
  for(int k=0;k<nxk;k++) for(int kd=0;kd<2;kd++){ if(S[k][kd][0]==0) continue;
    for(int cl=0;cl<4;cl++) printf("C %ld %.4f %d %d %.0f %.0f %.0f %.0f\n",N,xs[k],kd,cl,cnt[k][kd][cl][0],cnt[k][kd][cl][1],cnt[k][kd][cl][2],cnt[k][kd][cl][3]);
    printf("S %ld %.4f %d %.0f %.0f %.0f %.0f\n",N,xs[k],kd,S[k][kd][0],S[k][kd][1],S[k][kd][2],S[k][kd][3]); }
}
