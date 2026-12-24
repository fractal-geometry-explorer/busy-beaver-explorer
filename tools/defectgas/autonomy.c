// autonomy: does the tape near the slow (left) edge evolve on its own?
// Runs to step T0, keeps the first NK cells from the left edge, replaces the rest (mode 0: keeps it, 1: blank,
// 2: random 00-free blocks of length LEN then blank, 3: random bits of length LEN then blank) and continues with the head
// where it was (it must be inside the kept part).  At the first edge extension after each gap of GAP steps prints
// the block lengths of the first NB blocks.  With INS (mode 0), INS extra copies of the 10-cell period found at NK are
// inserted there first.   usage: autonomy M T0 NK mode seed LEN STEPS GAP NB [INS]
#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2],H[6][2];
int main(int argc,char**argv){ const char*m=argv[1]; long long T0=(long long)atof(argv[2]); long NK=atol(argv[3]); int mode=atoi(argv[4]); srand(atoi(argv[5])); long LEN=atol(argv[6]); long long ST=(long long)atof(argv[7]),GAP=(long long)atof(argv[8]); int NB=atoi(argv[9]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long L=1L<<27; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0; long long n=0;
  for(;n<T0;n++){ int r=tp[p]; int d=D[st][r]; tp[p]=W[st][r]; st=S[st][r]; p+=d; if(p<lo)lo=p; if(p>hi)hi=p; }
  if(mode){ if(p-lo>=NK){fprintf(stderr,"head outside kept part\n");return 1;} long x=lo+NK; for(long y=x;y<=hi;y++)tp[y]=0; hi=x-1;
    if(mode==2){ while(x<lo+NK+LEN){ int q=rand()%10; int k=q<2?3:(q<4?2:1); for(int i=0;i<k;i++)tp[x++]=1; tp[x++]=0; } hi=x; }
    if(mode==3){ while(x<lo+NK+LEN) tp[x++]=rand()&1; hi=x; } }
  if(argc>10){ long INS=atol(argv[10]); long x=lo+NK; for(int i=0;i<400;i++) if(tp[x+i]!=tp[x+10+i]){fprintf(stderr,"not periodic 10 at NK\n");return 1;}
    for(long y=hi;y>=x;y--) tp[y+10*INS]=tp[y]; for(long y=x;y<x+10*INS;y++) tp[y]=tp[x+10*INS+((y-x)%10)]; hi+=10*INS; }
  long long last=n; int ep=0;
  for(;n<T0+ST;n++){ int r=tp[p]; if(H[st][r]){printf("HALT at +%lld, cell %ld from the edge\n",n-T0,p-lo);return 0;} int d=D[st][r]; tp[p]=W[st][r]; st=S[st][r]; p+=d; if(p>hi)hi=p;
    if(p<lo){ lo=p; if(n-last>=GAP){ printf("%d +%lld ",++ep,n-T0); long run=0; int nb=0; for(long x=lo+1;x<=hi&&nb<NB;x++){ if(tp[x])run++; else { if(run)printf("%ld",run>9?9:run); else putchar('z'); run=0; nb++; } } puts(""); } last=n; } }
}
