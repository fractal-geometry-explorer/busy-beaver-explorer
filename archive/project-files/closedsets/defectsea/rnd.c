// rnd MACHINE TEMPLATE_TAPE HEADIDX STATE TRIALS STEPS DENS SEED: randomize defects (pairs 10->00) in pairs [3, n-6], run, count halts
#include "tm.h"
int main(int c,char**v){tm_machine m; tm_parse(v[1],&m); const char*s=v[2]; int L=strlen(s); int hidx=atoi(v[3]); int q0=v[4][0]-'A';
 int trials=atoi(v[5]); long long N=atoll(v[6]); double dens=atof(v[7]); srand(atoi(v[8]));
 long long SZ=1<<22; unsigned char*t=malloc(SZ); int halts=0;
 for(int tr=0;tr<trials;tr++){ memset(t,0,SZ); long long base=SZ/2; for(int i=0;i<L;i++) t[base+i]=s[i]-'0';
  char pat[4096]; int np=0;
  for(int k=3*2;k<L-12;k+=2){ int d = (rand()/(double)RAND_MAX)<dens; t[base+k]= d?0:1; t[base+k+1]=0; }
  long long h=base+hidx; int q=q0; long long i;
  for(i=0;i<N;i++){int y=t[h]; int ns=m.s[q][y]; if(ns<0){halts++; if(halts<=5){printf("halt trial %d step %lld pos %lld: ",tr,i,h-base); for(int k=0;k<L;k+=2) putchar(s[0]&&t[base+k]?'.':'x'); printf("\n");} break;} t[h]=m.w[q][y]; h+=m.d[q][y]; q=ns; if(h<10||h>SZ-10)break;}
 }
 printf("halts %d / %d\n",halts,trials);}
