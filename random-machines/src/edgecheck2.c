
// Check the edge decomposition on simple random walks. For each edge window [s,t) (shifted footprint reaching
// past the visited interval), compute the true cost e (cells to match, srw2 rule) and the quantities
// v (went below start), delta (now's distance to the edge, +1), gamma (start's distance to the edge at time s, +1),
// D (net displacement), R (range). Check e >= v+delta+min(gamma,|D|) and e >= R-|D|; accumulate
// edge = sum 2^-e, termA = sum over gamma<=|D| of 2^-(v+delta+gamma), termB = sum over gamma>|D| of 2^-ceil((R+v+delta)/2).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
int main(int argc,char**argv){
  long T=atol(argv[1]), S=atol(argv[2]); rs=atol(argv[3])*91+7;
  int32_t *p=malloc(4*(T+2)); int32_t *fv=malloc(4*(4*T+10)); long OFF=2*T+4;
  int32_t *pmax=malloc(4*(T+2)), *pmin=malloc(4*(T+2));     // running max/min BEFORE time s
  double sE=0,sA=0,sB=0, sE2=0,sA2=0,sB2=0; long viol1=0, viol2=0, nwin=0;
  for(long k=0;k<S;k++){
    long x=0; for(long u=0;u<=T;u++){ p[u]=(int32_t)x; if(u<T) x+=(rnd()&1)?1:-1; }
    long pnow=p[T], vlo=p[0], vhi=p[0]; for(long u=0;u<T;u++){ if(p[u]<vlo)vlo=p[u]; if(p[u]>vhi)vhi=p[u]; }
    for(long c=-T-2;c<=T+2;c++) fv[OFF+c]=-1; for(long u=0;u<T;u++) if(fv[OFF+p[u]]<0) fv[OFF+p[u]]=(int32_t)u;
    long rmx=-1000000000, rmn=1000000000; for(long u=0;u<T;u++){ pmax[u]=(int32_t)rmx; pmin[u]=(int32_t)rmn; if(p[u]>rmx)rmx=p[u]; if(p[u]<rmn)rmn=p[u]; }
    long mn=p[T-1], mx=p[T-1]; double E=0,A=0,B=0;
    for(long s=T-1;s>=0;s--){
      if(p[s]<mn)mn=p[s]; if(p[s]>mx)mx=p[s]; long R=mx-mn+1, D=pnow-p[s]; if(R-labs(D)>60) continue;
      long a=pnow+(mn-p[s]), b=pnow+(mx-p[s]);
      if(a>=vlo && b<=vhi) continue;                       // bulk window
      long ia=a<vlo?vlo:a, ib=b>vhi?vhi:b; long e=ib>=ia?ib-ia+1:0;
      for(long c=a;c<=b;c++){ if(c>=vlo && c<=vhi) continue; long oc=p[s]+(c-pnow); if(fv[OFF+oc]>=0 && fv[OFF+oc]<s) e++; }
      long v,delta,gamma; long aD=labs(D);
      long u;
      if(b>vhi){ v=p[s]-mn; u=mx-p[s]; delta=vhi-pnow+1; if(delta<0)delta=0; gamma = (s==0)?0 : pmax[s]-p[s]+1; if(gamma<0)gamma=0; }
      else     { v=mx-p[s]; u=p[s]-mn; delta=pnow-vlo+1; if(delta<0)delta=0; gamma = (s==0)?0 : p[s]-pmin[s]+1; if(gamma<0)gamma=0; }
      long mg = gamma<(u+1)?gamma:(u+1); long lb1 = v + (delta>mg?delta:mg), lb2 = R-aD; nwin++;
      if(e<lb1) viol1++; if(e<lb2) viol2++;
      E+=ldexp(1.0,-(int)e);
      if(gamma<=aD) A+=ldexp(1.0,-(int)(v+(delta>gamma?delta:gamma))); else B+=ldexp(1.0,-(int)((R+v+2)/2));
    }
    sE+=E; sA+=A; sB+=B; sE2+=E*E; sA2+=A*A; sB2+=B*B;
  }
  #define SE(s,s2) sqrt(((s2)/S-((s)/S)*((s)/S))/S)
  printf("%ld %ld %.4f %.4f %.4f %.4f %.4f %.4f %ld %ld %ld\n",T,S,sE/S,SE(sE,sE2),sA/S,SE(sA,sA2),sB/S,SE(sB,sB2),nwin,viol1,viol2);
}
