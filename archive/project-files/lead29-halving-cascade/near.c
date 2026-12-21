// Near-miss monitor. Machine 1 (129932, "A"): halts iff state C reads 0 at x with tape[x+1]==0 (then D reads 0, E reads tape[x+2]).
// Machine 2 (28668, "B"): halts iff state B reads 0 at x, tape[x+1]==0 (C0->0RD), tape[x+2]==1 (D1 halts).
// For every event (state S reading 0) away from the right edge, record d = (index of first '0' at or after x+1) - (x+1),
// i.e. d=0 is the halting-type configuration (up to the last cell). Histogram of d, and snapshots of the closest misses.
// usage: near MACHINE STEPS S  [report_every]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<25)
static unsigned char tape[N];
int main(int c,char**v){
  const char*m=v[1]; long long steps=atoll(v[2]); int S=v[3][0]-'A'; long long rep=c>4?atoll(v[4]):0;
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){nx[s][r]=-1;continue;} wr[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; nx[s][r]=p[2]-'A';}
  long long pos=N/2, lo=pos, hi=pos; int st=0; long long hist[64]={0}; long long edge=0;
  for(long long t=1;t<=steps;t++){
    int r=tape[pos];
    if(st==S && r==0){
      if(pos+3>=hi) edge++;
      else { int d=0; while(tape[pos+1+d]==1 && d<63) d++; hist[d]++;
        if(d<=1){ printf("NEAR d=%d t=%lld off=%lld/%lld ",d,t,pos-lo,hi-lo); for(long long i=pos-16;i<pos;i++)putchar('0'+tape[i]); printf("[%c]",'A'+st); for(long long i=pos;i<pos+16;i++)putchar('0'+tape[i]); putchar('\n'); fflush(stdout);} }
    }
    if(nx[st][r]<0){printf("HALT %lld\n",t);fflush(stdout);break;}
    tape[pos]=wr[st][r]; pos+=mv[st][r]; st=nx[st][r];
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(pos<2||pos>N-3){printf("TAPE FULL t=%lld\n",t);break;}
    if(rep && t%rep==0){ printf("REPORT t=%lld width=%lld left=%lld right=%lld edge=%lld hist:",t,hi-lo,N/2-lo,hi-N/2,edge); for(int i=0;i<12;i++)printf(" %lld",hist[i]); printf("\n"); fflush(stdout);}
  }
  printf("FINAL width=%lld edge=%lld hist:",hi-lo,edge); for(int i=0;i<20;i++)printf(" %lld",hist[i]); printf("\n");
}
