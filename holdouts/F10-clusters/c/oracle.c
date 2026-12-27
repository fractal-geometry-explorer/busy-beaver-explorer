// Transition oracle.  stdin: lines "MACHINE STATE MAXSTEPS TAPE" where TAPE is a 0/1 string and the head starts on
// its first cell in STATE; cells outside are 0.  Runs until the head is again at the left edge of the visited
// region in STATE (after at least one step), or halts, or MAXSTEPS.  Prints "steps tape" (tape trimmed of
// outer zeros on the right, starting at the head cell), or "HALT steps" / "LIMIT".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char tape[N];
static char line[1<<23];
int main(){
  char m[64],st[4]; double maxs;
  while(scanf("%63s %3s %lf %8000000s",m,st,&maxs,line)==4){
    int W[6][2],Mv[6][2],S[6][2];
    for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
      if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
    long L=strlen(line); long base=N/4; memset(tape,0,N);
    for(long i=0;i<L;i++) tape[base+i]=line[i]-'0';
    long p=base,lo=p,hi=base+L-1; int q=st[0]-'A',ST=q; unsigned long long t=0; int done=0;
    while(t<maxs){
      int b=tape[p]; int nq=S[q][b];
      if(nq<0){printf("HALT %llu\n",t);done=1;break;}
      tape[p]=W[q][b]; p+=Mv[q][b]; q=nq; t++;
      if(p<lo)lo=p; if(p>hi)hi=p;
      if(p==lo && q==ST){ long e=hi; while(e>p && !tape[e]) e--; printf("%llu ",t);
        for(long i=p;i<=e;i++) putchar('0'+tape[i]); putchar('\n'); done=1; break; }
      if(p<2||p>N-2){printf("OOB\n");done=1;break;}
    }
    if(!done) printf("LIMIT\n");
    fflush(stdout);
  }
  return 0;}
