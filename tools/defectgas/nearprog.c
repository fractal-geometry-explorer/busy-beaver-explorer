// nearprog: the near-edge program with an endless comb.  Starts from the real tape at step T0 (which must be the first
// extension of an edge episode, so that the whole tape is in the form the leftward pass leaves behind) and, at each
// later first extension after a gap of GAP steps, prints the block lengths of the first NB blocks and refills the
// rightmost comb (the last stretch of period 10 at least MINRUN cells long) to at least KEEP teeth by inserting teeth
// in its middle.  This is the real run only as long as what lies beyond the comb does not matter (see autonomy.c).
// usage: nearprog M T0 STEPS GAP NB KEEP
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){ const char*m=argv[1]; long long T0=(long long)atof(argv[2]),ST=(long long)atof(argv[3]),GAP=(long long)atof(argv[4]); int NB=atoi(argv[5]); long KEEP=atol(argv[6]); long MINRUN=2000;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1L<<28; unsigned char*tp=calloc(L,1); long p=L/4,lo=p,hi=p; int st=0; long long n=0; long inserted=0;
  for(;n<T0;n++){ int r=tp[p]; int d=D[st][r]; tp[p]=W[st][r]; st=S[st][r]; p+=d; if(p<lo)lo=p; if(p>hi)hi=p; }
  long long last=n-GAP; int ep=0;
  for(;n<T0+ST;n++){ int r=tp[p]; if(H[st][r]){printf("HALT at +%lld, cell %ld from the edge\n",n-T0,p-lo);return 0;} int d=D[st][r]; tp[p]=W[st][r]; st=S[st][r]; p+=d; if(p>hi)hi=p;
    if(p<lo){ lo=p; if(n-last>=GAP){
        // refill: rightmost period-10 run
        long e=-1,b=-1; long run=0; for(long x=hi-10;x>lo;x--){ if(tp[x]==tp[x+10]) run++; else { if(run>=MINRUN){ b=x+1; e=x+run+10; break; } run=0; } }
        long teeth= b<0?0:(e-b)/10;
        if(b>=0 && teeth<KEEP){ long INS=KEEP; long x=b+((e-b)/20)*10; memmove(tp+x+10*INS,tp+x,hi-x+1); for(long y=x;y<x+10*INS;y++) tp[y]=tp[x+10*INS+((y-x)%10)]; hi+=10*INS; inserted+=INS; teeth+=INS; }
        printf("%d +%lld comb %ld inserted %ld | ",++ep,n-T0,teeth,inserted); long rn=0; int nb=0; for(long x=lo+1;x<=hi&&nb<NB;x++){ if(tp[x])rn++; else { if(rn)printf("%ld",rn>9?9:rn); else putchar('z'); rn=0; nb++; } } puts(""); fflush(stdout);
        if(b<0){ printf("no comb left\n"); return 0; } }
      last=n; } }
}
