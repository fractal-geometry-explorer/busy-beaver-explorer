// run_shapes.c: the transfer-start shapes of the run of 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- from blank tape.
// At every moment of start shape (head at the right end in state E; movers, a run of at least 2 pairs, Q's 0) it prints
//   S step n0=.. f=.. rest=g,g, | items
// the items of the tape left of Q, nearest first: a separator (M = 00110, J = 00111, 0 or 1 a single bit, B the left
// end 0^inf 1) and the number of pairs on its right.  Only the first DEPTH items, and the whole tape every EVERY-th time.
// usage: gcc -O2 -o run_shapes run_shapes.c && ./run_shapes STEPS DEPTH EVERY      (3e9 steps: 20 s, 12,599 lines)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[6][2]={{1,0},{1,1},{1,0},{1,0},{1,0},{0,-1}}, R[6][2]={{1,0},{0,1},{0,0},{1,1},{0,1},{1,0}}, S[6][2]={{1,2},{0,5},{3,4},{4,0},{2,3},{4,-1}};
#define N (1<<26)
static unsigned char *tp;
// token: sep (0:'0',1:'1',2:M,3:J,4:B(bottom 1),5:Z(nothing)) *4 + gapclass(0,1,2,3+)
static long big[2][24][24]; // [is_top][near][deeper]
static long hdr[4][4][3][4]; // n0class(2,3,4,5+), fuelclass(0,1,2,3+), nrest(0,1,2+), min rest class
static inline int cls(long g){return g>3?3:(int)g;}
int main(int argc,char**argv){
  long maxs=atol(argv[1]); int depth=atoi(argv[2]); long fullevery=atol(argv[3]);
  tp=calloc(N,1); long p=N/4, lo=p, hi=p; int st=0; long nstart=0; long s;
  for(s=0;s<maxs;s++){
    if(st==4 && p>hi){ // head at right end beyond last cell written
      long i=hi; int nm=0; long g; int minrest=3; long fuel=-1;
      for(;;){ g=0; while(i-1>=lo && tp[i]==1 && tp[i-1]==0){g++; i-=2;}
        if(i-4>=lo && tp[i]==0&&tp[i-1]==1&&tp[i-2]==1&&tp[i-3]==0&&tp[i-4]==0){ if(nm==0) fuel=g; else if(cls(g)<minrest) minrest=cls(g), (void)0; if(nm>0 && g==0) minrest=0; nm++; i-=5; } else break; }
      // g = Q's run, tp[i] = Q bit
      if(nm>=1 && g>=2 && i>=lo && tp[i]==0 && minrest>=1){
        nstart++; int lim = (nstart%fullevery==0)? 1<<30 : depth; int cnt=0;
        printf("S %ld n0=%ld f=%ld rest=",s,g,fuel);
        { long j=hi; int k=0; for(;;){ long q=0; while(j-1>=lo && tp[j]==1 && tp[j-1]==0){q++; j-=2;} if(j-4>=lo && tp[j]==0&&tp[j-1]==1&&tp[j-2]==1&&tp[j-3]==0&&tp[j-4]==0){ if(k>0) printf("%ld,",q); k++; j-=5;} else break; } }
        printf(" |"); i--;
        while(cnt<lim){ long gg=0; while(i-1>=lo && tp[i]==1 && tp[i-1]==0){gg++; i-=2;}
          char sep;
          if(i<lo) sep='Z'; else if(i==lo && tp[i]==1) sep='B';
          else if(i-4>=lo && tp[i-1]==1&&tp[i-2]==1&&tp[i-3]==0&&tp[i-4]==0){ sep=tp[i]?'J':'M'; i-=5; }
          else { sep='0'+tp[i]; i--; }
          printf(" %c%ld",sep,gg); cnt++; if(sep=='B'||sep=='Z') break; }
        printf("%s\n", cnt>=lim?" ...":"");
      }
    }
    int x=tp[p]; int ns=S[st][x]; if(ns<0){printf("HALT %ld\n",s);break;} tp[p]=W[st][x];
    if(p<lo)lo=p; if(p>hi)hi=p;
    p+=R[st][x]?1:-1; st=ns; if(p<1||p>N-2){printf("OUT\n");break;}
  }
  printf("steps %ld starts %ld tape %ld\n",s,nstart,hi-lo+1);
  return 0; }
