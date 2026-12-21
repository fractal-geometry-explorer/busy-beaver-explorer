#include "tm.h"
// rnd4 MACHINE TRIALS STEPS DENS AMAX : random two-lattice D-turn tapes
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); int T=atoi(v[2]); long long N=atoll(v[3]); double dens=atof(v[4]); int AM=atoi(v[5]);
 srand(12345); long long SZ=1<<23; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<T;tr++){ memset(t,0,SZ); int np=100+rand()%300; int A=3+rand()%AM; int off=rand()%3; if(A>np-5)A=np-5;
  long long lo=SZ/2; long long hi=lo+2*np-1;
  for(int i=0;i<np;i++){ long long p=lo+2*i; t[p]=1; t[p+1]=0;
    int def=0; if(i>=3&&i<A&&(i+off)%3==0) def=(rand()<dens*RAND_MAX);
    if(i>=A && i<np-1 && ((p-hi-1)%6+6)%6==0) def=(rand()<dens*RAND_MAX);
    if(i==np-1) def=1;
    if(def) t[p]=0; }
  long long h=hi-1; int q=3;
  for(long long s=0;s<N;s++){int y=t[h]; int nq=m.s[q][y]; if(nq<0){halts++; printf("halt trial %d A %d np %d step %lld\n",tr,A,np,s); break;} t[h]=m.w[q][y]; h+=m.d[q][y]; q=nq; if(h<2||h>SZ-2) break;}
 }
 printf("halts %d / %d\n",halts,T);}
