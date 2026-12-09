/* lsim.c: direct simulation of 1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA from blank tape.
   Prints the tape (cells from leftmost to rightmost visited) each time the head reaches a new leftmost cell... 
   usage: lsim MAXSTEPS EVERY  -> prints "step state tape" at left-end visits (head at leftmost visited cell), every EVERY-th */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char t[N];
/* state A..F = 0..5, write, move(+1 R), next (-1 halt) */
static const int W[6][2]={{1,0},{1,0},{0,1},{1,1},{1,0},{0,1}};
static const int Mv[6][2]={{1,1},{-1,-1},{0,-1},{-1,-1},{1,-1},{1,-1}};
static const int Nx[6][2]={{1,4},{2,4},{-1,3},{4,1},{0,5},{3,0}};
int main(int c,char**v){
  long long max=atoll(v[1]); long long every=c>2?atoll(v[2]):1; long long cnt=0;
  long p=N/2,lo=p,hi=p; int s=0; long long i;
  for(i=0;i<max;i++){
    int b=t[p]; int ns=Nx[s][b];
    if(ns<0){printf("HALT %lld\n",i);return 0;}
    if(p==lo && s==0){ if(cnt++%every==0){ printf("%lld %ld ",i,p-lo); for(long q=lo;q<=hi;q++) putchar('0'+t[q]); putchar('\n');} }
    t[p]=W[s][b]; p+=Mv[s][b]; s=ns; if(p<lo)lo=p; if(p>hi)hi=p;
  }
  return 0;
}
