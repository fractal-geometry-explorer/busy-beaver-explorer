#include "tm.h"
// rnd6 MACHINE TRIALS STEPS DENS NSEG : random multi-segment lattices (each segment own phase), last pair defect, state D at hi-1
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); int T=atoi(v[2]); long long N=atoll(v[3]); double dens=atof(v[4]); int NS=atoi(v[5]);
 srand(777); long long SZ=1<<23; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<T;tr++){ memset(t,0,SZ); int np=100+rand()%300; int ns=1+rand()%NS; int cut[16]; int off[16];
  for(int k=0;k<ns;k++){cut[k]=3+rand()%(np-6); off[k]=rand()%3;} 
  for(int a=0;a<ns;a++)for(int b=a+1;b<ns;b++) if(cut[b]<cut[a]){int x=cut[a];cut[a]=cut[b];cut[b]=x;}
  long long lo=SZ/2; long long hi=lo+2*np-1;
  for(int i=0;i<np;i++){ long long p=lo+2*i; t[p]=1; t[p+1]=0; int seg=-1; for(int k=0;k<ns;k++) if(i>=cut[k]) seg=k;
    int def=0; int lastR = (i>= (ns? cut[ns-1]:0));
    if(i>=3 && i<np-1){ if(seg==ns-1) def= (((p-hi-1)%6+6)%6==0); else if(seg>=0) def=((i+off[seg])%3==0); if(def) def=(rand()<dens*RAND_MAX);} 
    if(i==np-1) def=1;
    if(def) t[p]=0; }
  long long h=hi-1; int q=3;
  for(long long s=0;s<N;s++){int y=t[h]; int nq=m.s[q][y]; if(nq<0){halts++; break;} t[h]=m.w[q][y]; h+=m.d[q][y]; q=nq; if(h<2||h>SZ-2) break;}
 }
 printf("halts %d / %d\n",halts,T);}
