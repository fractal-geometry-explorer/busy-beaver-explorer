// next_start.c: for each tape on stdin (left to right, head at the right end in state E) run
// 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- to the next moment of start shape and print it in the format of
// run_shapes.c, or HALT / TIMEOUT.   usage: gcc -O2 -o next_start next_start.c && ./next_start MAXSTEPS < tapes
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,1},{1,0},{1,0},{1,0},{0,-1}}, R[6][2]={{1,0},{0,1},{0,0},{1,1},{0,1},{1,0}}, S[6][2]={{1,2},{0,5},{3,4},{4,0},{2,3},{4,-1}};
#define N 400000
static unsigned char tp[N]; static char line[100000];
int main(int argc,char**argv){
  long maxs=atol(argv[1]);
  while(fgets(line,sizeof line,stdin)){
    int n=strlen(line); while(n&&(line[n-1]=='\n'))n--;
    memset(tp,0,N); long lo=N/2, p=lo; for(int k=0;k<n;k++) tp[p++]=line[k]-'0'; long hi=p-1; int st=4; long s; int done=0;
    for(s=0;s<maxs;s++){
      if(s>0 && st==4 && p>hi){
        long i=hi; int nm=0; long g; long gs[64]; int ok=1;
        for(;;){ g=0; while(i-1>=lo && tp[i]==1 && tp[i-1]==0){g++; i-=2;}
          if(i-4>=lo && tp[i]==0&&tp[i-1]==1&&tp[i-2]==1&&tp[i-3]==0&&tp[i-4]==0){ if(nm<64) gs[nm]=g; if(nm>0&&g==0) ok=0; nm++; i-=5; } else break; }
        if(ok && nm>=1 && nm<64 && g>=2 && i>=lo && tp[i]==0){
          printf("S %ld n0=%ld f=%ld rest=",s,g,gs[0]); for(int k=1;k<nm;k++) printf("%ld,",gs[k]); printf(" |");
          i--;
          for(;;){ long gg=0; while(i-1>=lo && tp[i]==1 && tp[i-1]==0){gg++; i-=2;}
            char sep;
            if(i<lo) sep='Z'; else if(i==lo && tp[i]==1) sep='B';
            else if(i-4>=lo && tp[i-1]==1&&tp[i-2]==1&&tp[i-3]==0&&tp[i-4]==0){ sep=tp[i]?'J':'M'; i-=5; }
            else { sep='0'+tp[i]; i--; }
            printf(" %c%ld",sep,gg); if(sep=='B'||sep=='Z') break; }
          printf("\n"); done=1; break; }
      }
      int x=tp[p]; int ns=S[st][x]; if(ns<0){printf("HALT %ld\n",s);done=1;break;} tp[p]=W[st][x];
      if(p<lo)lo=p; if(p>hi)hi=p; p+=R[st][x]?1:-1; st=ns; if(p<1||p>N-2){printf("OUT\n");done=1;break;}
    }
    if(!done) printf("TIMEOUT\n");
  }
  return 0; }
