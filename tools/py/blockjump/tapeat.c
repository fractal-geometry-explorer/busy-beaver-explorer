/* Plain simulation of any two-symbol machine, printing the tape at the given steps in run.py's T-line format
   (without the leading "T"): step, leftmost non-blank cell (or the head), head cell, state, 0, cells.
   usage: tapeat MACHINE t1 t2 ...   (increasing).  Prints HALT <t> and stops if the machine halts first. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1L<<26)
static unsigned char tape[N];
int main(int argc,char**argv){
  const char*m=argv[1]; int ns_=(strlen(m)+1)/7;
  int nw[26][2],mv[26][2],ns[26][2];
  for(int s=0;s<ns_;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'||p[2]-'A'>=ns_){ns[s][r]=-1;continue;}
    nw[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; ns[s][r]=p[2]-'A';}
  long pos=N/2,lo=pos,hi=pos; int st=0; long long t=0; int k=2;
  while(k<argc){ long long target=atoll(argv[k++]);
    while(t<target){int r=tape[pos]; int s2=ns[st][r]; if(s2<0){printf("HALT %lld\n",t);return 0;}
      tape[pos]=nw[st][r]; pos+=mv[st][r]; st=s2; t++; if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(pos<=0||pos>=N-1){printf("TAPE %lld\n",t);return 1;}}
    long a=lo,b=hi; while(a<pos&&!tape[a])a++; while(b>pos&&!tape[b])b--;
    printf("%lld %ld %ld %c 0 ",t,a-N/2,pos-N/2,'A'+st); for(long i=a;i<=b;i++)putchar('0'+tape[i]); putchar('\n'); fflush(stdout);}
  return 0;
}
