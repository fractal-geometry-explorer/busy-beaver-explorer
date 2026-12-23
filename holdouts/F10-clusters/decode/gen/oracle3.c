// Excursion oracle (generic).  stdin lines: MACHINE STATE GAP MAXSTEPS TAPE
// The head starts on the first cell of TAPE (a 0/1 string) in STATE; cells outside are 0.
// An "event" is: head at the left edge of the visited region in STATE.  A "resting event" is an event that is
// followed by more than GAP steps without another event.  The program runs until the first resting event after
// the start and prints "steps tape" as of that event (tape from the head cell, trailing zeros stripped),
// or "HALT steps" / "LIMIT".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char tape[N],snap[N];
static char line[1<<21];
int main(){
  char m[64],st[4]; double maxs; long gap;
  while(scanf("%63s %3s %ld %lf %2000000s",m,st,&gap,&maxs,line)==5){
    int W[6][2],Mv[6][2],S[6][2];
    for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
      if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
    long L=strlen(line); long base=N/4; memset(tape,0,N);
    for(long i=0;i<L;i++) tape[base+i]=line[i]-'0';
    long p=base,lo=p,hi=base+L-1; int q=st[0]-'A',ST=q; unsigned long long t=0; int done=0;
    long long lastev=-1; long sp=0,shi=0; unsigned long long st_t=0;
    while(t<maxs){
      if(lastev>=0 && (long long)t-lastev>gap){ long e=shi; while(e>sp && !snap[e-sp]) e--; printf("%llu ",st_t);
        for(long i=sp;i<=e;i++) putchar('0'+snap[i-sp]); putchar('\n'); done=1; break; }
      int b=tape[p]; int nq=S[q][b];
      if(nq<0){printf("HALT %llu\n",t);done=1;break;}
      tape[p]=W[q][b]; p+=Mv[q][b]; q=nq; t++;
      if(p<lo)lo=p; if(p>hi)hi=p;
      if(p==lo && q==ST){ lastev=t; st_t=t; sp=p; shi=hi; memcpy(snap,tape+p,hi-p+1); }
      if(p<2||p>N-2){printf("OOB\n");done=1;break;}
    }
    if(!done) printf("LIMIT\n");
    fflush(stdout);
  }
  return 0;}
