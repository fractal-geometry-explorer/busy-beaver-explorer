// zpert: lemma odds for "the zone never reaches the right end" of 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA.
// Real orbit of the bit model from 001 to lap T; then TRIALS perturbed copies: flip one random bit among the
// first FRAC of the word (the zone is about 0.42 of it), run N laps, record halt lap and the smallest gap
// between the last copy-mode state and the word end.
// usage: zpert T N TRIALS FRAC SEED
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
enum{X,P,Y,Q};
static const unsigned char D[4][2]={{P,X},{X,Y},{X,Q},{Y,Y}}; static const unsigned char INV[4]={1,1,0,0};
static uint64_t rs; static uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
// one lap; returns 0 halt, 1 ok; *gap = n - last copy-mode index
static int lap(unsigned char*w,long*n,long*gap){int s=X;long bad=0;for(long j=1;j<*n;j++){int b=w[j];w[j]=b^INV[s];int s2=D[s][b];if(s2>=Y)bad=j;s=s2;}
  if(s==X||s==Q)return 0; if(s==P){w[(*n)++]=1;w[(*n)++]=0;}else{w[(*n)++]=1;w[(*n)++]=1;w[(*n)++]=0;} *gap=*n-bad; return 1;}
int main(int c,char**v){long T=atol(v[1]),N=atol(v[2]);int TR=atoi(v[3]);double F=atof(v[4]);rs=atol(v[5])*2654435761ULL+12345;
  size_t cap=3*(T+N)+100; unsigned char*w=calloc(cap,1),*u=calloc(cap,1); long n=3; w[0]=0;w[1]=0;w[2]=1; long g;
  long realmin=1L<<60; for(long t=1;t<=T;t++){ if(!lap(w,&n,&g)){printf("real halts %ld\n",t);return 0;} if(t>T/2&&g<realmin)realmin=g; }
  // real margin: min gap / n over the second half, and the real continuation for N laps
  memcpy(u,w,n); long m=n, rmin=1L<<60; double rminr=1; for(long t=1;t<=N;t++){ if(!lap(u,&m,&g)){printf("real halts later\n");return 0;} if(g<rmin)rmin=g; if((double)g/m<rminr)rminr=(double)g/m; }
  printf("T=%ld n=%ld real: min gap next %ld laps = %ld (min ratio gap/n %.3f)\n",T,n,N,rmin,rminr);
  int halts=0; long lapsum=0; double ratios=0; int hist[10]={0};
  for(int k=0;k<TR;k++){ memcpy(u,w,n); m=n; long j=1+rnd()%(long)((F<0?-F:F)*n); if(F<0){for(long i=1;i<=j;i++)u[i]=rnd()&1;} else u[j]^=1; double mr=1; int h=0; long t;
    for(t=1;t<=N;t++){ if(!lap(u,&m,&g)){h=1;break;} double r=(double)g/m; if(r<mr)mr=r; }
    lapsum+= h? t : N; if(h){halts++; printf("  halt: flip at %ld (%.3f of word) halts at lap +%ld\n",j,(double)j/n,t);} else { ratios+=mr; hist[(int)(mr*10)>9?9:(int)(mr*10)]++; }
  }
  printf("trials %d halts %d laps %ld rate per lap %.2e; survivors' min gap/n histogram (tenths):",TR,halts,lapsum,(double)halts/lapsum);
  for(int i=0;i<10;i++)printf(" %d",hist[i]); printf("\n"); return 0;}
