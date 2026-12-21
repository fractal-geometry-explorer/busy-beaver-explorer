
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
// edge decomposition of a read-position path p[0..T-1] with next position pnow
static int32_t *FV,*PMX,*PMN; static long FOFF;
static void edge_terms(const int32_t *p,long T,long pnow,double *E,double *A,double *B){
  long vlo=p[0],vhi=p[0]; for(long u=0;u<T;u++){ if(p[u]<vlo)vlo=p[u]; if(p[u]>vhi)vhi=p[u]; }
  for(long c=vlo-2;c<=vhi+2;c++) FV[FOFF+c]=-1; for(long u=0;u<T;u++) if(FV[FOFF+p[u]]<0) FV[FOFF+p[u]]=(int32_t)u;
  long rmx=-2000000000,rmn=2000000000; for(long u=0;u<T;u++){ PMX[u]=(int32_t)rmx; PMN[u]=(int32_t)rmn; if(p[u]>rmx)rmx=p[u]; if(p[u]<rmn)rmn=p[u]; }
  long mn=p[T-1],mx=p[T-1]; double e_=0,a_=0,b_=0;
  for(long s=T-1;s>=0;s--){
    if(p[s]<mn)mn=p[s]; if(p[s]>mx)mx=p[s]; long R=mx-mn+1,D=pnow-p[s]; if(R-labs(D)>60) continue;
    long a=pnow+(mn-p[s]),b=pnow+(mx-p[s]); if(a>=vlo&&b<=vhi) continue;
    long ia=a<vlo?vlo:a, ib=b>vhi?vhi:b; long e=ib>=ia?ib-ia+1:0;
    for(long c=a;c<=b;c++){ if(c>=vlo&&c<=vhi) continue; long oc=p[s]+(c-pnow); if(oc>=vlo-1&&oc<=vhi+1&&FV[FOFF+oc]>=0&&FV[FOFF+oc]<s) e++; }
    long v,u,dl,g; if(b>vhi){ v=p[s]-mn; u=mx-p[s]; dl=vhi-pnow+1; g=(s==0)?0:PMX[s]-p[s]+1; } else { v=mx-p[s]; u=p[s]-mn; dl=pnow-vlo+1; g=(s==0)?0:p[s]-PMN[s]+1; }
    if(dl<0)dl=0; if(g<0)g=0; long aD=labs(D);
    e_+=ldexp(1.0,-(int)e); if(g<=aD) a_+=ldexp(1.0,-(int)(v+(dl>g?dl:g))); else b_+=ldexp(1.0,-(int)((R+v+2)/2));
  }
  for(long c=vlo-2;c<=vhi+2;c++) FV[FOFF+c]=-1;
  *E=e_; *A=a_; *B=b_;
}

// walk where a share delta of steps are copied runs (mean 4.6) pushing OUTWARD (away from the middle of the last 100 steps' range)
int main(int argc,char**argv){
  long T=atol(argv[1]),S=atol(argv[2]); double delta=atof(argv[3]); rs=atol(argv[4])*13+1; double mu=4.6;
  double pst=delta/(mu*(1-delta)+delta); uint64_t thr=(uint64_t)(pst*18446744073709551615.0), cont=(uint64_t)((1-1/mu)*18446744073709551615.0);
  FOFF=T+8; FV=malloc(4*(2*T+20)); for(long c=0;c<2*T+20;c++) FV[c]=-1; PMX=malloc(4*(T+2)); PMN=malloc(4*(T+2)); int32_t *p=malloc(4*(T+2));
  double sE=0,sA=0,sB=0;
  for(long k=0;k<S;k++){ long x=0,left=0; for(long u=0;u<=T;u++){ p[u]=(int32_t)x; if(u==T)break; int dd;
      if(left==0&&rnd()<thr){ left=1; while(rnd()<cont) left++; }
      if(left>0){ left--; long a=x,b=x; for(long w=(u>100?u-100:0);w<u;w++){ if(p[w]<a)a=p[w]; if(p[w]>b)b=p[w]; } dd = (2*x>=a+b)?1:-1; }
      else dd=(rnd()&1)?1:-1; x+=dd; }
    double E,A,B; edge_terms(p,T,p[T],&E,&A,&B); sE+=E; sA+=A; sB+=B; }
  printf("%ld %.2f %ld %.4f %.4f %.4f\n",T,delta,S,sE/S,sA/S,sB/S);
}
