// runto M T VS: run T steps, then print state, and tape from head (mirrored: head, head-1, ...) to lo, and cells right of head
#include <stdio.h>
#include <stdlib.h>
#define N (1<<16)
static unsigned char tape[N];
int main(int argc,char**argv){char*m=argv[1];int nw[6][2],mv[6][2],ns[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*p=m+s*7+r*3; if(p[2]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
 unsigned long long T=strtoull(argv[2],0,10); long pos=N/2,lo=pos,hi=pos; int st=0;
 for(unsigned long long t=0;t<T;t++){int r=tape[pos];int s2=ns[st][r]; if(s2<0){printf("HALT %llu\n",t);return 0;}
  tape[pos]=nw[st][r]; pos+=mv[st][r]; st=s2; if(pos<lo)lo=pos; if(pos>hi)hi=pos; }
 printf("%c ",'A'+st); for(long i=hi;i>pos;i--)putchar('0'+tape[i]); putchar('|'); for(long i=pos;i>=lo;i--)putchar('0'+tape[i]); putchar('\n');}
