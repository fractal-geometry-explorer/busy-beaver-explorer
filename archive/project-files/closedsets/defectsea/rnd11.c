#include "tm.h"
// rnd11 MACHINE TRIALS STEPS NSMAX SEED: D-turn tape built right to left: last pair defect, bulk lattice (hi anchored),
// then up to NSMAX extra segments; boundary gap = 1 mod 3 and >= 7, or 2 mod 3 and >= 11; inside segments gaps multiple of 3
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); int T=atoi(v[2]); long long N=atoll(v[3]); int NS=atoi(v[4]); srand(atoi(v[5]));
 long long SZ=1<<23; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<T;tr++){ memset(t,0,SZ); int np=60+rand()%400; long long lo=SZ/2; long long hi=lo+2*np-1;
  for(int i=0;i<np;i++){t[lo+2*i]=1;t[lo+2*i+1]=0;}
  int i=np-1; t[lo+2*i]=0; i-=3*(1+rand()%3);
  int ns=rand()%(NS+1); int cuts[8]; for(int k=0;k<ns;k++) cuts[k]=3+rand()%(np-6); 
  for(int a=0;a<ns;a++)for(int b=a+1;b<ns;b++) if(cuts[b]>cuts[a]){int x=cuts[a];cuts[a]=cuts[b];cuts[b]=x;}
  int ci=0; int dens=1+rand()%4;
  while(i>=3){ t[lo+2*i]=0; int g;
    if(ci<ns && i<=cuts[ci]){ ci++; if(rand()%2) g=7+3*(rand()%5); else g=11+3*(rand()%5); }
    else g=3*(1+rand()%dens);
    i-=g; }
  long long h=hi-1; int q=3;
  for(long long s=0;s<N;s++){int y=t[h]; int nq=m.s[q][y]; if(nq<0){halts++; printf("halt trial %d\n",tr); break;} t[h]=m.w[q][y]; h+=m.d[q][y]; q=nq; if(h<2||h>SZ-2) break;}
 }
 printf("NS %d halts %d / %d\n",NS,halts,T);}
