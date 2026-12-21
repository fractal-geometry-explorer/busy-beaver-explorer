#include "tm.h"
// rnd7 MACHINE TRIALS STEPS G PBIG: defects with gaps multiple of 3 pairs, or any gap >= G pairs (prob PBIG); last pair defect, gap to it from hi side multiple of 3 pairs
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); int T=atoi(v[2]); long long N=atoll(v[3]); int G=atoi(v[4]); double pb=atof(v[5]);
 srand(99); long long SZ=1<<23; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<T;tr++){ memset(t,0,SZ); int np=100+rand()%300; long long lo=SZ/2; long long hi=lo+2*np-1;
  for(int i=0;i<np;i++){t[lo+2*i]=1;t[lo+2*i+1]=0;}
  int i=np-1; t[lo+2*i]=0; i-=1+3*(1+rand()%3)-1; // first bulk defect at offset multiple of 3 from (np) 
  while(i>=3){ t[lo+2*i]=0; int g; if(rand()<pb*RAND_MAX) g=G+rand()%12; else g=3*(1+rand()%4); i-=g; }
  long long h=hi-1; int q=3;
  for(long long s=0;s<N;s++){int y=t[h]; int nq=m.s[q][y]; if(nq<0){halts++; break;} t[h]=m.w[q][y]; h+=m.d[q][y]; q=nq; if(h<2||h>SZ-2) break;}
 }
 printf("G %d pbig %.2f halts %d / %d\n",G,pb,halts,T);}
