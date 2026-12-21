// stream MACHINE STEPS CUT : letters of the crossing sequence at absolute cut CUT (between CUT-1 and CUT).
// Upper case X: head enters the right side in state X; lower case y: comes back in state Y.
#include <stdio.h>
#include <stdlib.h>
#define T 40000000
int Wr[6][2],Mv[6][2],Nx[6][2]; unsigned char tape[T];
int main(int argc,char**argv){ char*s=argv[1]; long steps=atol(argv[2]); long cut=atol(argv[3])+T/2;
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){char*p=s+q*7+b*3; if(p[0]=='-'){Nx[q][b]=-1;continue;} Wr[q][b]=p[0]-'0'; Mv[q][b]=p[1]=='R'?1:-1; Nx[q][b]=p[2]-'A';}
  long pos=T/2,t; int q=0;
  for(t=0;t<steps;t++){ int b=tape[pos]; int nq=Nx[q][b]; if(nq<0)break; tape[pos]=Wr[q][b]; long np=pos+Mv[q][b];
    if(pos==cut-1&&np==cut) putchar('A'+nq); else if(pos==cut&&np==cut-1) putchar('a'+nq); pos=np;q=nq; }
  putchar('\n'); }
