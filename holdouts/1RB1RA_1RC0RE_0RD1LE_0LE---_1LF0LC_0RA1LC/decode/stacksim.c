// Stack model of 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC (rules as in py/stack.py). Usage: stacksim N K
// runs N macro steps and prints the word c M (c = the run entry L[0], M nearest first, trailing zeros cut) at every K-th pass start.
#include <stdio.h>
#include <stdlib.h>
// dump pass-start words c M (top first, trailing zeros trimmed) every K passes, as digit strings (values<10 assumed; else 'X')
#define CAP (1<<26)
int *L,*M; long nl,nm;
static inline int mget(long i){ return (nm-1-i>=0)?M[nm-1-i]:0; }
int main(int argc,char**argv){ long N=atol(argv[1]); long K=atol(argv[2]); L=malloc(4L*CAP); M=malloc(4L*CAP);
  int mode=2; nl=0; L[nl++]=1; nm=0; M[nm++]=3; M[nm++]=1; long passes=0;
  for(long n=0;n<N;n++){
    if(mode==0){ int t=mget(0);
      if(t>=2){ while(nm<1)M[nm++]=0; M[nm-1]=t-2; M[nm++]=1; mode=1; }
      else if(t==1){ int u=mget(1); nm-=2; if(nm<0)nm=0; L[nl++]=u+1; }
      else { int c=mget(1); if(c>=1){ nm--; if(nl)L[nl-1]++; else L[nl++]=0; mode=2;}
        else { int c2=mget(2); if(c2==0){ nm-=3; if(nm<0)nm=0; M[nm++]=1; if(nl)L[nl-1]++; else L[nl++]=0; mode=1;}
          else { printf("HALT-BR at %ld\n",n); return 0; } } }
      continue; }
    int c=M[nm-1];
    if(mode==1){
      if(nl==0){ nm--; L[nl++]=c; mode=0; passes++;
        if(passes%K==0){ long bot=0; while(bot<nm&&M[bot]==0)bot++; putchar(L[0]<10?'0'+L[0]:'X');
          for(long i=nm-1;i>=bot;i--) putchar(M[i]<10?'0'+M[i]:'X'); putchar('\n'); }
        continue;}
      int a=L[nl-1];
      if(a==1){ nl--; M[nm-1]=c+3; }
      else { L[nl-1]=a-2; M[nm-1]=c+2; mode=2; }
    } else {
      if(nl==0){ nm--; L[nl++]=c+1; mode=0; passes++; continue;}
      int a=L[nl-1];
      if(a<=1){ nl--; M[nm++]=(a==0?1:2); mode=1; }
      else { L[nl-1]=a-2; M[nm++]=1; }
    }
  }
}
