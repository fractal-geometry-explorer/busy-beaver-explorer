// Minimal model of the escape-time blow-up, with no history at all.
// N states; each state is "full" (both transitions usable) w.p. u, else exactly one
// of its two transitions (random symbol) is usable. Usable transitions: random write,
// random move, random target among all N states (states are all "visited").
// Start at a random state on a tape of random bits; run until an unusable (state,symbol)
// pair is read. Report mean steps (capped) vs u.
// usage: minimal N trials cap seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
int main(int argc,char**argv){
  long N=atol(argv[1]), T=atol(argv[2]), cap=atol(argv[3]); rs=atol(argv[4])*31337+7;
  uint8_t *ok=malloc(2*N),*wr=malloc(2*N),*mv=malloc(2*N); int32_t *nx=malloc(4*2*N);
  long W=2*cap+16; uint8_t *tape=malloc(W);
  double us[]={0.2,0.3,0.4,0.5,0.55,0.6,0.65,0.7,0.75,0.8};
  for(int a=0;a<10;a++){
    double u=us[a]; double sum=0; long capped=0;
    for(long tr=0;tr<T;tr++){
      if(tr%200==0) for(long s=0;s<N;s++){            // fresh random table every 200 trials
        int full = (rnd()%1000000) < (uint64_t)(u*1000000);
        int one = rnd()&1;
        for(int b=0;b<2;b++){ long i=2*s+b; ok[i]= full || b==one; uint64_t r=rnd();
          wr[i]=r&1; mv[i]=(r>>1)&1; nx[i]=(int32_t)((r>>2)%N); }
      }
      for(long c=0;c<W;c+=8){ uint64_t r=rnd(); for(int k=0;k<8&&c+k<W;k++) tape[c+k]=(r>>k)&1; }
      long pos=cap+8, st=rnd()%N, t;
      for(t=0;t<cap;t++){ int sym=tape[pos]; long i=2*st+sym; if(!ok[i]) break;
        tape[pos]=wr[i]; pos+=mv[i]?1:-1; st=nx[i]; }
      sum+=t; if(t==cap) capped++;
    }
    printf("u=%.2f  mean escape %.1f  (capped %.3f)\n",u,sum/T,(double)capped/T);
  }
}
