// chkdoor: count the steps where state X has 1 1 on the two cells after the head (side R or L).  For
// 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC (X = C, side R) every halt is preceded by such a step.
// usage: chkdoor MACHINE STEPS R|L X
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
unsigned char tape[N];
int main(int argc,char**argv){
  const char*m=argv[1]; long long T=atoll(argv[2]); char side=argv[3][0]; int X=argv[4][0]-'A';
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3;
    if(p[0]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; nx[s][r]=p[2]-'A';}
  long pos=N/2; int st=0; int dd= side=='R'?1:-1; long long v=0, x1=0, x0=0, x1o=0;
  for(long long t=0;t<T;t++){
    int r=tape[pos]; if(nx[st][r]<0){printf("HALT at %lld\n",t);return 0;}
    if(st==X){ if(tape[pos+dd]&&tape[pos+2*dd]) v++; if(tape[pos+dd]) x1++; else x0++; }
    tape[pos]=wr[st][r]; pos+=mv[st][r]; st=nx[st][r];
  }
  printf("%s %lld steps: state %c with 11 ahead: %lld (next cell 1: %lld, 0: %lld)\n",m,T,'A'+X,v,x1,x0);
}
