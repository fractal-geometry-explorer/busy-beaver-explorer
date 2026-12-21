
// Simple random walk of length T: split the trap-bound sum into bulk windows (shifted footprint
// entirely inside the visited interval: weight 2^-R) and edge windows (some cells outside;
// a free match only where the original cell was also unvisited at the window start).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
int main(int argc,char**argv){
  long T=atol(argv[1]), S=atol(argv[2]); rs=atol(argv[3])*77+1;
  int32_t *p=malloc(4*(T+2)); int32_t *fv=malloc(4*(4*T+10)); long OFF=2*T+4;
  double sb=0,se=0,sb2=0,se2=0;
  for(long k=0;k<S;k++){
    long x=0; for(long u=0;u<=T;u++){ p[u]=(int32_t)x; if(u<T) x+=(rnd()&1)?1:-1; }
    long pnow=p[T], vlo=p[0], vhi=p[0]; for(long u=0;u<T;u++){ if(p[u]<vlo)vlo=p[u]; if(p[u]>vhi)vhi=p[u]; }
    for(long c=-T-2;c<=T+2;c++) fv[OFF+c]=-1; for(long u=0;u<T;u++) if(fv[OFF+p[u]]<0) fv[OFF+p[u]]=(int32_t)u;
    long mn=p[T-1], mx=p[T-1]; double B=0,E=0;
    for(long s=T-1;s>=0;s--){
      if(p[s]<mn)mn=p[s]; if(p[s]>mx)mx=p[s]; long R=mx-mn+1, D=pnow-p[s]; if(R-labs(D)>60) continue;
      long a=pnow+(mn-p[s]), b=pnow+(mx-p[s]);
      if(a>=vlo && b<=vhi){ B+=ldexp(1.0,-(int)R); continue; }
      long ia=a<vlo?vlo:a, ib=b>vhi?vhi:b; long e=ib>=ia?ib-ia+1:0;
      for(long c=a;c<=b;c++){ if(c>=vlo && c<=vhi) continue; long oc=p[s]+(c-pnow); if(fv[OFF+oc]>=0 && fv[OFF+oc]<s) e++; }
      E+=ldexp(1.0,-(int)e);
    }
    sb+=B; sb2+=B*B; se+=E; se2+=E*E;
  }
  printf("%ld %ld %.5f %.5f %.5f %.5f\n",T,S,sb/S,sqrt((sb2/S-(sb/S)*(sb/S))/S),se/S,sqrt((se2/S-(se/S)*(se/S))/S));
}
