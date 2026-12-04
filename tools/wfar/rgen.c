#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// random 6-state TMs (one undefined transition), keep those that run T steps without halting and visit >= W cells
int main(int argc,char**argv){ srand(atoi(argv[1])); int N=atoi(argv[2]); long T=atol(argv[3]); int Wmin=atoi(argv[4]);
  static unsigned char tape[1<<20]; int got=0;
  while(got<N){ int wr[12],mv[12],nx[12]; for(int i=0;i<12;i++){wr[i]=rand()&1;mv[i]=rand()&1;nx[i]=rand()%6;}
    wr[0]=1;mv[0]=1;nx[0]=1; int h=1+rand()%11; 
    memset(tape,0,sizeof tape); int p=1<<19,lo=p,hi=p,s=0; long t; int halted=0;
    for(t=0;t<T;t++){ int b=tape[p]; int k=2*s+b; if(k==h){halted=1;break;} tape[p]=wr[k]; p+=mv[k]?1:-1; s=nx[k]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<10||p>(1<<20)-10){halted=2;break;} }
    if(halted||hi-lo<Wmin) continue;
    for(int q=0;q<6;q++){ if(q) putchar('_'); for(int b=0;b<2;b++){int k=2*q+b; if(k==h) printf("---"); else printf("%d%c%c",wr[k],mv[k]?'R':'L','A'+nx[k]);}} putchar('\n'); got++; }
}
