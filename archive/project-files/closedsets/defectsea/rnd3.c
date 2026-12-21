// like rnd but defects placed with gaps that are multiples of G (in pairs), gap = G*(1+geometric)
#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); const char*s=v[2]; int L=strlen(s); int hidx=atoi(v[3]); int q0=v[4][0]-'A';
 int trials=atoi(v[5]); long long N=atoll(v[6]); double p=atof(v[7]); srand(atoi(v[8])); int G=atoi(v[9]); int first=atoi(v[10]);
 long long SZ=1<<22; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<trials;tr++){ memset(t,0,SZ); long long base=SZ/2; for(int i=0;i<L;i++) t[base+i]=s[i]-'0';
  for(int k=first*2;k<L-16;k+=2){ t[base+k]=1; t[base+k+1]=0; }
  int pos=first; while(1){ pos+=G; while((rand()/(double)RAND_MAX)<p) pos+=G; if(2*pos>=L-16) break; t[base+2*pos]=0; }
  long long h=base+hidx; int q=q0; long long i;
  for(i=0;i<N;i++){int y=t[h]; int ns=m.s[q][y]; if(ns<0){halts++; if(halts<=3) printf("halt trial %d step %lld pos %lld\n",tr,i,(h-base)/2); break;} t[h]=m.w[q][y]; h+=m.d[q][y]; q=ns;}
 }
 printf("halts %d / %d\n",halts,trials);}
