/* Stages of the halt chain of Y and Z (holdouts/halving-cascade/README.md, section 5); plain cell-by-cell simulation.
   usage: chain MACHINE STEPS
   Prints one line each time a rightward sweep turns back on a 1 in one of these ways:
     S1  C turns with 0 0 after the 1: `A> 0 0 1 0 0` has become `1 1 1 0 0`
     S2  F turns with 1 1 0 0 after the 1: the run of 1s is cut to `0 1 1 0 0`
     S3  F turns with 0 0 after the 1: a run of three 0s now lies right of the head
   Line: stage, step, cells from the left end, width, 10 cells before and 8 from the head. Tape: 2^27 cells. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<27)
static unsigned char tape[N];
int main(int argc,char**argv){
  const char*m=argv[1]; long long steps=(long long)atof(argv[2]);
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
  long long pos=N/2,lo=pos,hi=pos; int st=0,prevd=1;
  for(long long t=1;t<=steps;t++){
    int r=tape[pos]; if(nx[st][r]<0){printf("HALT %lld\n",t);return 1;}
    int d=mv[st][r];
    if(prevd==1 && d==-1 && r==1 && pos+4<hi){
      const char*k=0;
      if(st==2 && tape[pos+1]==0&&tape[pos+2]==0) k="S1 (C turns, makes 111 00)";
      if(st==5 && tape[pos+1]==1&&tape[pos+2]==1&&tape[pos+3]==0&&tape[pos+4]==0) k="S2 (F turns at 1 1 1 0 0, makes 0 1 1 0 0)";
      if(st==5 && tape[pos+1]==0&&tape[pos+2]==0) k="S3 (F turns at 1 0 0: wall left of head)";
      if(k){printf("%s t=%lld off=%lld width=%lld ",k,t,pos-lo,hi-lo); for(long long i=pos-10;i<pos+8;i++){ if(i==pos)printf("[%c]",'A'+st); printf("%d",tape[i]); } printf("\n"); fflush(stdout);}
    }
    tape[pos]=wr[st][r]; pos+=d; st=nx[st][r];
    if(pos>hi)hi=pos; if(pos<lo)lo=pos;
    prevd=d;
  }
  printf("done %lld\n",steps);
}
