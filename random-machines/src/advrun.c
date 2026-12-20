
// Worst-case copied moves: each step is "copied" with probability delta, and a copied move always
// points toward the origin (the strongest confinement). Other steps are fair +-1.
// Report the bulk-type sum W = sum over backward windows of 2^-range, at the end of the walk.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
int main(int argc,char**argv){
  long T=atol(argv[1]), S=atol(argv[2]); double delta=atof(argv[3]); rs=atol(argv[4])*11+5;
  int32_t *p=malloc(4*(T+1)); double sum=0,sum2=0; double mu=atof(argv[5]); double pstart=delta/(mu*(1-delta)+delta); uint64_t thr=(uint64_t)(pstart*18446744073709551615.0); uint64_t cont=(uint64_t)((1-1/mu)*18446744073709551615.0);
  for(long k=0;k<S;k++){
    long x=0; long left=0; for(long u=0;u<T;u++){ p[u]=(int32_t)x; int d; if(left==0 && rnd()<thr) { left=1; while(rnd()<cont) left++; } if(left>0){ left--; d = x>0?-1:(x<0?1:((rnd()&1)?1:-1)); } else d=(rnd()&1)?1:-1; x+=d; }
    long mn=p[T-1],mx=p[T-1]; double W=0;
    for(long s=T-1;s>=0;s--){ if(p[s]<mn)mn=p[s]; if(p[s]>mx)mx=p[s]; long R=mx-mn+1; if(R>200) break; W+=ldexp(1.0,-(int)R); }
    sum+=W; sum2+=W*W;
  }
  printf("%ld %.2f %ld %.4f %.4f\n",T,delta,S,sum/S,sqrt((sum2/S-(sum/S)*(sum/S))/S));
}
