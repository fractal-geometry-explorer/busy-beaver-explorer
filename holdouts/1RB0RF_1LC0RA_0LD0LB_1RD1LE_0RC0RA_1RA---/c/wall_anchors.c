/* usage: gcc -O2 -o wall_anchors wall_anchors.c && ./wall_anchors STEPS > anchors.txt   (2e10 steps: ~1.5 min)
   HZ anchors of wall zones in the blank-tape run of 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---.
   An anchor is the start of pass R2 of a zone behind a wall: state A, the 7 cells left of the head read 0100101,
   and further left (01)^B (10)^m 1100 (10)^n (tape order: ... 1 1 0 0 (10)^m (01)^B 0 1 0 0 1 0 1 [head]).
   Prints: step wallpos(from left end) n m B  and the 12 cells left of the counter block. */
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  long long N=atoll(argv[1]);
  int W[6][2]={{1,0},{1,0},{0,0},{1,1},{0,0},{1,-1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{1,1},{1,0}}, Q[6][2]={{1,5},{2,0},{3,1},{3,4},{2,0},{0,-1}};
  long S=1L<<26; unsigned char*t=calloc(S,1); long p=S/2,lo=p,hi=p; int q=0;
  for(long long n=1;n<=N;n++){
    int b=t[p];
    if(q==0 && p-lo>20 && t[p-1]==1&&t[p-2]==0&&t[p-3]==1&&t[p-4]==0&&t[p-5]==0&&t[p-6]==1&&t[p-7]==0){
      long i=p-8; long B=0,m=0,c=0;
      while(i>lo+1 && t[i]==1 && t[i-1]==0){B++; i-=2;}      /* (01)^B read right to left: cells 0 1 */
      while(i>lo+1 && t[i]==0 && t[i-1]==1){m++; i-=2;}      /* (10)^m */
      if(i>lo+4 && t[i]==0&&t[i-1]==0&&t[i-2]==1&&t[i-3]==1){
        long wp=i-3; i-=4;
        while(i>lo+1 && t[i]==0 && t[i-1]==1){c++; i-=2;}
        printf("%lld %ld %ld %ld %ld ",n,wp-lo,c,m,B);
        for(long j=i-11;j<=i;j++) putchar(j>=lo? '0'+t[j]:'.');
        putchar('\n');
      }
    }
    if(Q[q][b]<0){printf("HALT %lld\n",n);return 0;}
    t[p]=W[q][b]; p+=D[q][b]; q=Q[q][b];
    if(p<lo)lo=p; if(p>hi)hi=p;
  }
  return 0;
}
