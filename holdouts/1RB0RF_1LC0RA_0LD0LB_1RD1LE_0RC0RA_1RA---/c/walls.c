/* Walls in the blank-tape run of 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---.
   usage: gcc -O2 -o walls walls.c && ./walls STEPS EVERY
   Every EVERY steps prints: step, head (from left end), visited width, number of wall marks, and their positions
   (from the left end). A wall mark is "1 1" or "0 0 0" strictly inside the visited tape, at least 60 cells from the
   head and 300 from the right end (passes make such words only next to the head, the right end makes its own). */
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long long N=atoll(argv[1]),E=atoll(argv[2]);
  /* A0 1RB A1 0RF B0 1LC B1 0RA C0 0LD C1 0LB D0 1RD D1 1LE E0 0RC E1 0RA F0 1RA F1 halt */
  int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, Q[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
  long S=1L<<25; unsigned char*t=calloc(S,1); long p=S/2,lo=p,hi=p; int q=0;
  for(long long n=1;n<=N;n++){
    int b=t[p]; if(Q[q][b]<0){printf("HALT %lld\n",n);return 0;}
    t[p]=W[q][b]; p+=D[q][b]; q=Q[q][b];
    if(p<lo)lo=p; if(p>hi)hi=p;
    if(n%E==0){
      int k=0; static long pos[100000];
      for(long i=lo+1;i<hi-300;i++){
        if(labs(i-p)<60) continue;
        if((t[i]&&t[i+1]) || (!t[i]&&!t[i+1]&&!t[i+2]&&i+2<hi)){ if(k<100000)pos[k++]=i-lo; i+=2;}
      }
      printf("%lld %ld %ld %d",n,p-lo,hi-lo,k);
      for(int j=0;j<k&&j<40;j++)printf(" %ld",pos[j]);
      printf("\n"); fflush(stdout);
    }
  }
  return 0;
}
