
// Machine paths (machines still exploring when XMAX of the table is used): the three factors of the term A bound,
// each times sqrt(n). SRW limits: sqrt(n)E[2^-g/2] -> 2.043, sqrt(n)E[4^-v] -> 1.064, sqrt(n)E[2^-d] -> 0.997.
//   g at time s: max(0, max_{k<s}(p_k - p_s) + 1)   (right edge; left edge by mirror, both averaged)
//   window of n steps from s: v = -min_{0<=k<=n}(p_{s+k}-p_s), d = max(0, max_{0<=k<n}(p_{s+k}-p_{s+n}) + 1)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static uint64_t rs;
static inline uint64_t rnd(void){uint64_t z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline uint64_t below(uint64_t n){uint64_t lim=UINT64_MAX-UINT64_MAX%n,r;do r=rnd();while(r>=lim);return r%n;}
#define NL 6
double sP[NL],sF[NL],sPF[NL],cPF[NL]; double bF[NL][5],bC[NL][5];
int main(int argc,char**argv){
  long N=atol(argv[1]),M=atol(argv[2]); double XMAX=atof(argv[3]); rs=atol(argv[4])*41+7;
  long ns[NL]={10,30,100,300,1000,3000}; double sg[NL]={0},cg[NL]={0},sv[NL]={0},sd[NL]={0},cw[NL]={0};
  long TMAX=20000000, ORG=TMAX+8; uint8_t *tape=calloc(2*ORG+16,1),*wr=malloc(2*N),*mv=malloc(2*N);
  int32_t *nx=malloc(8*N),*uc=malloc(8*N),*ph=malloc(4*TMAX); long kept=0;
  for(long m=0;m<M;m++){
    for(long i=0;i<2*N;i++){uint64_t r=below(4*(uint64_t)N);wr[i]=r&1;mv[i]=(r>>1)&1;nx[i]=(int32_t)(r>>2);}
    memset(uc,0,8*N); long nused=0,pos=0,lo=0,hi=0,t; int st=0; long sf=0;
    for(t=0;t<TMAX&&nused<XMAX*2*N;t++){ ph[t]=(int32_t)pos; long c=ORG+pos; int sym=tape[c]; long i=2L*st+sym;
      if(uc[i]==0){nused++;sf=0;} else sf++; uc[i]++; tape[c]=wr[i]; pos+=mv[i]?1:-1; st=nx[i];
      if(pos<lo)lo=pos; if(pos>hi)hi=pos; if(sf>50*N+20000) break; }
    if(nused>=XMAX*2*N){ kept++; long T=t; ph[T]=(int32_t)pos;
      for(int q=0;q<NL;q++){ long n=ns[q]; if(T<=n) continue;
        // g at time s=n (from the machine's start): one sample per side
        for(int side=0;side<2;side++){ long sg_=side?1:-1; long mx=-1L<<40; for(long k=0;k<n;k++){ long dd=sg_*(ph[k]-ph[n]); if(dd>mx) mx=dd; }
          long g=mx+1; if(g<0) g=0; sg[q]+=pow(2.0,-g/2.0); cg[q]+=1; }
        // future factors at random starts s
        for(int rep=0;rep<200;rep++){ long s=(long)below(T-n); for(int side=0;side<2;side++){ long sg_=side?1:-1;
          long mn=0,mx=-1L<<40; for(long k=0;k<=n;k++){ long dd=sg_*(ph[s+k]-ph[s]); if(dd<mn) mn=dd; if(k<n){ long e=sg_*(ph[s+k]-ph[s+n]); if(e>mx) mx=e; } }
          long v=-mn, dl=mx+1; if(dl<0) dl=0; sv[q]+=pow(4.0,-(double)v); sd[q]+=pow(2.0,-(double)dl); cw[q]+=1; } } } }
    if(nused>=XMAX*2*N){ long T=t; int32_t *pmx=malloc(4*(T+1)),*pmn=malloc(4*(T+1)); pmx[0]=pmn[0]=ph[0];
      for(long k=1;k<=T;k++){ pmx[k]=ph[k]>pmx[k-1]?ph[k]:pmx[k-1]; pmn[k]=ph[k]<pmn[k-1]?ph[k]:pmn[k-1]; }
      for(int q=0;q<NL;q++){ long n=ns[q]; if(T<=n+1) continue;
        for(int rep=0;rep<400;rep++){ long s=1+(long)below(T-n-1); for(int side=0;side<2;side++){ long sg_=side?1:-1;
          long g = side? (pmx[s-1]-ph[s]+1) : (ph[s]-pmn[s-1]+1); if(g<0) g=0;
          long mn=0,mx=-1L<<40; for(long k=0;k<=n;k++){ long dd=sg_*(ph[s+k]-ph[s]); if(dd<mn) mn=dd; if(k<n){ long e=sg_*(ph[s+k]-ph[s+n]); if(e>mx) mx=e; } }
          long v=-mn, dl=mx+1; if(dl<0) dl=0; double P=pow(2.0,-g/2.0), F=pow(2.0,-(double)v-dl/2.0);
          sP[q]+=P; sF[q]+=F; sPF[q]+=P*F; cPF[q]+=1; { int b=g<4?(int)g:4; bF[q][b]+=F; bC[q][b]+=1; } } } }
      free(pmx); free(pmn); }
    for(long cc=lo-2;cc<=hi+2;cc++) tape[ORG+cc]=0;
  }
  for(int q=0;q<NL;q++) if(cPF[q]>0) printf("I %ld %.4f %.6f %.6f %.0f\n",ns[q],(sPF[q]/cPF[q])/((sP[q]/cPF[q])*(sF[q]/cPF[q])),sP[q]/cPF[q],sF[q]/cPF[q],cPF[q]);
  for(int q=0;q<NL;q++) if(cPF[q]>0){ printf("B %ld",ns[q]); for(int b=0;b<5;b++) printf(" %.5f %.0f", bC[q][b]?sqrt(ns[q])*bF[q][b]/bC[q][b]:-1, bC[q][b]); printf("\n"); }
  printf("kept %ld\n",kept);
  for(int q=0;q<NL;q++) printf("F %ld %.4f %.4f %.4f %.0f %.0f\n",ns[q],sqrt(ns[q])*sg[q]/cg[q],sqrt(ns[q])*sv[q]/cw[q],sqrt(ns[q])*sd[q]/cw[q],cg[q],cw[q]);
}