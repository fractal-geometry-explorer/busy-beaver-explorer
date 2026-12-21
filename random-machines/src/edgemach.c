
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

int main(int argc,char**argv){
  long N=atol(argv[1]),M=atol(argv[2]); rs=atol(argv[3])*1009+11; double xs[]={0.005,0.01,0.02,0.05}; int NX=4;
  long TMAX=20000000, ORG=TMAX+8; FOFF=ORG; FV=malloc(4*(2*ORG+16)); for(long c=0;c<2*ORG+16;c++) FV[c]=-1; PMX=malloc(4*TMAX); PMN=malloc(4*TMAX);
  uint8_t *tape=calloc(2*ORG+16,1),*wr=malloc(2*N),*mv=malloc(2*N); int32_t *nx=malloc(8*N),*uc=malloc(8*N),*ph=malloc(4*TMAX),*q=malloc(4*TMAX);
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mv[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(uc,0,8*N); long nused=0,pos=0,lo=0,hi=0; int st=0,k=0; long sf=0;
    for(long t=0;t<TMAX&&k<NX;t++){
      ph[t]=(int32_t)pos; long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym; int fresh=(uc[i]==0);
      if(fresh){nused++;sf=0;} else sf++; uc[i]++; tape[c]=wr[i]; pos+=mv[i]?1:-1; st=nx[i]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(fresh&&nused>=xs[k]*2*N){ double E,A,B,Es,As,Bs; edge_terms(ph,t+1,pos,&E,&A,&B);
        long xx=0; for(long u=0;u<=t+1;u++){ q[u]=(int32_t)xx; xx+=(rnd()&1)?1:-1; } edge_terms(q,t+1,q[t+1],&Es,&As,&Bs);
        printf("%ld %.3f %ld %.5f %.5f %.5f %.5f %.5f %.5f\n",N,xs[k],t+1,E,A,B,Es,As,Bs); fflush(stdout); k++; }
      if(sf>50*N+20000) break;
    }
    for(long cc=lo-2;cc<=hi+2;cc++) tape[ORG+cc]=0;
  }
}
