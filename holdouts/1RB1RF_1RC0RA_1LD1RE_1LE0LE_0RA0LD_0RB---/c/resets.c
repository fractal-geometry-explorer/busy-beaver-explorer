/* resets.c: the turns of the left pass at the leftmost visited cell (the reset sweeps).
 *   resets START NSTEPS
 * Prints for each: the step, a hash of the cells right of the head (trailing 0s cut), and their number.  Two runs
 * that ever share a configuration share every later line, so disjoint hash sets mean the runs have not met. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define N (1<<24)
static unsigned char tape[N];
/* The table of 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- (states A..F = 0..5; S = -1 is the halt F1). */
int W[6][2]={{1,1},{1,0},{1,1},{1,0},{0,0},{0,0}};
int D[6][2]={{1,1},{1,1},{-1,1},{-1,-1},{1,-1},{1,0}};
int S[6][2]={{1,5},{2,0},{3,4},{4,4},{0,3},{1,-1}};
int main(int c,char**v){int s=v[1][0]-'A';long n=atol(v[2]);int p=N/2;int lo=p,hi=p;
 for(long t=0;t<n;t++){int r=tape[p];if(S[s][r]<0){printf("HALT %ld\n",t);return 0;}
  if(s==4&&r==0&&p==lo){int h=hi;while(h>p&&!tape[h])h--;uint64_t x=1469598103934665603ULL;for(int i=p+1;i<=h;i++){x^=tape[i]+1;x*=1099511628211ULL;}
   printf("%ld %016llx %d\n",t,(unsigned long long)x,h-p);}
  tape[p]=W[s][r];p+=D[s][r];s=S[s][r];if(p<lo)lo=p;if(p>hi)hi=p;}
 return 0;}
