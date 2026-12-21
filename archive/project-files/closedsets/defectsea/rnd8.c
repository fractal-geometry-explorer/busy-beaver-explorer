#include "tm.h"
// rnd8 MACHINE TRIALS STEPS ZP G: D-turn tapes: bulk right-anchored lattice; within ZP pairs of lo, defects of any phase,
// consecutive defects either multiple of 3 pairs apart or >= G pairs apart.
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); int T=atoi(v[2]); long long N=atoll(v[3]); int ZP=atoi(v[4]); int G=atoi(v[5]);
 srand(4242); long long SZ=1<<23; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<T;tr++){ memset(t,0,SZ); int np=100+rand()%300; long long lo=SZ/2; long long hi=lo+2*np-1;
  for(int i=0;i<np;i++){t[lo+2*i]=1;t[lo+2*i+1]=0;}
  int i=np-1; t[lo+2*i]=0; i-=3*(1+rand()%2);
  int dens=rand()%3; // bulk density choice
  while(i>=3){ int inz = i < ZP; t[lo+2*i]=0; int g;
    if(inz && rand()%3==0) g=G+rand()%8; else g=3*(1+rand()%(2+dens*2));
    i-=g; }
  long long h=hi-1; int q=3; int hl=0;
  for(long long s=0;s<N;s++){int y=t[h]; int nq=m.s[q][y]; if(nq<0){halts++; hl=1; break;} t[h]=m.w[q][y]; h+=m.d[q][y]; q=nq; if(h<2||h>SZ-2) break;}
 }
 printf("ZP %d G %d halts %d / %d\n",ZP,G,halts,T);}
