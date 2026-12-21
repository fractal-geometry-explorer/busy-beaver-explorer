#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// TM 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA ; run from state A on 0^56 W ; W from argv: g1 g2 [g3]
static const char *TM="1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA";
int main(int argc,char**argv){
  int wr[6][2],mv[6][2],nx[6][2];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=TM+q*7+3*b; if(x[0]=='-'){nx[q][b]=-1;continue;} wr[q][b]=x[0]-'0'; mv[q][b]=x[1]=='R'?1:-1; nx[q][b]=x[2]-'A';}
  long g1=atol(argv[1]), g2=atol(argv[2]), maxs=atol(argv[3]);
  long N=4000000; unsigned char*t=calloc(N,1); long off=N/2, p=off;
  long i=off+56; i+=g1; for(int k=0;k<6;k++)t[i++]=1; i+=g2; for(int k=0;k<6;k++)t[i++]=1; i+=6; for(int k=0;k<9;k++)t[i++]=1; i++; for(int k=0;k<7;k++)t[i++]=1;
  int s=0;
  for(long n=0;n<maxs;n++){ int b=t[p]; if(nx[s][b]<0){printf("HALT %ld\n",n);return 0;} t[p]=wr[s][b]; p+=mv[s][b]; s=nx[s][b]; if(p<10||p>N-10){printf("EDGE %ld\n",n);return 0;} }
  printf("NOHALT\n"); return 0;}
