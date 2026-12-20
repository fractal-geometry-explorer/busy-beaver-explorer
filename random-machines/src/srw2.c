// Scaling of the backward-window sum for a simple random walk of length t:
// W = sum over windows [s,t] of 2^-e, e = cells of the footprint (shifted to start at the
// current position) lying inside the visited interval. Also reports the same sum restricted
// to moments when the walk is NOT at its running max or min, and P(at an edge).
// usage: srw t samples seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
int main(int argc,char**argv){
  long T=atol(argv[1]), S=atol(argv[2]); rs=atol(argv[3])*77+1;
  int32_t *p=malloc(4*(T+2)); double sum=0,sum2=0,sumnoedge=0; long nedge=0; double s2=0,s2sq=0;
  int32_t *fv=malloc(4*(4*T+10)); long OFF=2*T+4;
  for(long k=0;k<S;k++){
    long x=0,lo=0,hi=0; for(long u=0;u<=T;u++){ p[u]=(int32_t)x; if(x<lo)lo=x; if(x>hi)hi=x; if(u<T) x+=(rnd()&1)?1:-1; }
    long pnow=x; // window positions p[0..T-1], next read at pnow = p[T]
    long vlo=lo,vhi=hi; // includes pnow; treat visited as read cells p[0..T-1]
    vlo=p[0]; vhi=p[0]; for(long u=0;u<T;u++){ if(p[u]<vlo)vlo=p[u]; if(p[u]>vhi)vhi=p[u]; }
    int edge = (pnow<vlo || pnow>vhi);
    for(long c=-T-2;c<=T+2;c++) fv[OFF+c]=-1; for(long u=0;u<T;u++) if(fv[OFF+p[u]]<0) fv[OFF+p[u]]=(int32_t)u;
    long mn=p[T-1], mx=p[T-1]; double W=0, W2=0;
    for(long s=T-1;s>=0;s--){ if(p[s]<mn)mn=p[s]; if(p[s]>mx)mx=p[s]; long R=mx-mn+1,D=pnow-p[s]; if(R-labs(D)>60) continue;
      long a=pnow+(mn-p[s]), b=pnow+(mx-p[s]); long ia=a<vlo?vlo:a, ib=b>vhi?vhi:b; long e=ib>=ia?ib-ia+1:0; W+=ldexp(1.0,-(int)e);
      long e2=e; for(long c=a;c<=b;c++){ if(c>=vlo && c<=vhi) continue; long oc=p[s]+(c-pnow); if(fv[OFF+oc]>=0 && fv[OFF+oc]<s) e2++; }
      W2+=ldexp(1.0,-(int)e2); }
    sum+=W; sum2+=W*W; s2+=W2; s2sq+=W2*W2; if(edge) nedge++; else sumnoedge+=W;
  }
  printf("t=%-8ld mean W2 (both ends blank required) %.2f (sd %.2f) | mean W %.2f  (sd of mean %.2f)  P(at new edge) %.4f  mean W when not at edge %.2f\n",
         T,s2/S,sqrt((s2sq/S-(s2/S)*(s2/S))/S),sum/S,sqrt((sum2/S-(sum/S)*(sum/S))/S),(double)nedge/S,sumnoedge/(S-nedge));
}
