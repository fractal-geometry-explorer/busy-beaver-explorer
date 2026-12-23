// Descent-turn oracle (generic).  stdin lines: MACHINE STATE G MAXSTEPS LEFT RIGHT   (LEFT may be "-")
// Tape = LEFT RIGHT (0/1 strings, blank outside); head on the first cell of RIGHT in STATE.
// A "major left turn" is a point where the head, moving left, reaches a leftmost position and then travels at
// least G cells to the right of it; symmetrically for right turns (only alternating major turns are counted).
// The start is taken to be a major left turn.  The program stops at the first later major left turn, made in
// STATE, whose position is to the left of the previous major left turn, and prints
//   steps pos LEFT' RIGHT'     (the configuration when the head arrived at that turning point; pos relative to start)
// or HALT steps / LIMIT / OOB.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
#define UN 4000000
static unsigned char tape[N];
static char L[1<<20],R[1<<20];
static long upos[UN]; static unsigned char uval[UN];
int main(){
  char m[64],st[4]; double maxs; long G;
  while(scanf("%63s %3s %ld %lf %1000000s %1000000s",m,st,&G,&maxs,L,R)==6){
    int W[6][2],Mv[6][2],S[6][2];
    for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*t=m+7*q+3*b;
      if(t[0]=='-'){S[q][b]=-1;W[q][b]=1;Mv[q][b]=1;}else{W[q][b]=t[0]-'0';Mv[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}}
    long ll=L[0]=='-'?0:strlen(L), rl=strlen(R); long base=N/2; memset(tape,0,N);
    for(long i=0;i<ll;i++) tape[base-ll+i]=L[i]-'0';
    for(long i=0;i<rl;i++) tape[base+i]=R[i]-'0';
    long p=base,lo=base-ll,hi=base+rl-1; int q=st[0]-'A',ST=q; unsigned long long t=0; int done=0;
    int dirn=1; long ext=p; long lastL=p; long nu=0; int sq=q; unsigned long long stt=0; int have=0;
    while(t<maxs){
      int b=tape[p]; int nq=S[q][b];
      if(nq<0){printf("HALT %llu\n",t);done=1;break;}
      if(dirn==-1&&have){ if(nu<UN){upos[nu]=p;uval[nu]=b;nu++;} else {printf("UNDO\n");done=1;break;} }
      tape[p]=W[q][b]; p+=Mv[q][b]; q=nq; t++;
      if(p<lo)lo=p; if(p>hi)hi=p;
      if(p<2||p>N-2){printf("OOB\n");done=1;break;}
      if(dirn==1){ if(p>ext)ext=p; else if(ext-p>=G){dirn=-1;ext=p;nu=0;sq=q;stt=t;have=1;} }
      else{ if(p<ext){ext=p;nu=0;sq=q;stt=t;have=1;}
        else if(p-ext>=G){ // major left turn at ext
          if(sq==ST&&ext<lastL){
            for(long i=nu-1;i>=0;i--)tape[upos[i]]=uval[i];
            long a=lo; while(a<ext&&!tape[a])a++; long e=hi; while(e>ext&&!tape[e])e--;
            printf("%llu %ld ",stt,ext-base);
            if(a>=ext)putchar('-'); else for(long i=a;i<ext;i++)putchar('0'+tape[i]);
            putchar(' '); for(long i=ext;i<=e;i++)putchar('0'+tape[i]); putchar('\n'); done=1; break; }
          lastL=ext; dirn=1; ext=p; have=0; }
      }
    }
    if(!done) printf("LIMIT\n");
    fflush(stdout);
  }
  return 0;}
