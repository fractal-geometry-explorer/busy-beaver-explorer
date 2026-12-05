// chk111: at every step, check that no 111 starts at the head (offset 0) except in state X, and none starts at
// offset 1, on side R (towards larger cells) or L. Any 111 on that side must have been created at offset 0 or 1
// (from blank tape), so this checks the whole side.  usage: chk111 MACHINE STEPS R|L X
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
unsigned char tape[N];
int main(int argc,char**argv){
  const char*m=argv[1]; long long T=atoll(argv[2]); char side=argv[3][0]; int X=argv[4][0]-'A';
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3;
    if(p[0]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; nx[s][r]=p[2]-'A';}
  long pos=N/2,lo=pos,hi=pos; int st=0; int dd= side=='R'?1:-1; long long viol0=0,viol1=0,exc=0;
  for(long long t=0;t<T;t++){
    int r=tape[pos]; if(nx[st][r]<0){printf("HALT at %lld\n",t);return 0;}
    if(tape[pos]&&tape[pos+dd]&&tape[pos+2*dd]){ if(st==X) exc++; else { if(!viol0) printf("offset0 violation t=%lld state %c\n",t,'A'+st); viol0++; } }
    if(tape[pos+dd]&&tape[pos+2*dd]&&tape[pos+3*dd]){ if(!viol1) printf("offset1 violation t=%lld state %c\n",t,'A'+st); viol1++; }
    tape[pos]=wr[st][r]; pos+=mv[st][r]; st=nx[st][r]; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(pos<100||pos>N-100){printf("tape overflow at %lld\n",t);return 1;}
  }
  printf("%s %lld steps: offset0 violations %lld, offset1 violations %lld, exception-state occurrences %lld, width %ld\n",m,T,viol0,viol1,exc,hi-lo+1);
}
