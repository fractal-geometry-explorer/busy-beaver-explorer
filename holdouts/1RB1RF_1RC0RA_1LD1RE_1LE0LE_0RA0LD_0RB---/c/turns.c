/* turns.c: the tape at the turns of the left pass (state E reads 0; the carry starts on the next cell).
 *   turns START PRE NSTEPS EVERY
 * START is the start state (A: this machine; B: 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---; D: the mirror of
 * 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB), PRE a word written left of the head first (- for none).
 * Prints, for every EVERY-th turn: the step, the visited cells up to and including the head, the cells right of it. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char tape[N];
/* The table of 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- (states A..F = 0..5; S = -1 is the halt F1). */
int W[6][2]={{1,1},{1,0},{1,1},{1,0},{0,0},{0,0}};
int D[6][2]={{1,1},{1,1},{-1,1},{-1,-1},{1,-1},{1,0}};
int S[6][2]={{1,5},{2,0},{3,4},{4,4},{0,3},{1,-1}};
int main(int c,char**v){int s=v[1][0]-'A';const char*pre=v[2];long n=atol(v[3]);long every=atol(v[4]);
 int p=N/2;int lo=p,hi=p;if(pre[0]!='-'){for(int i=0;pre[i];i++)tape[p++]=pre[i]-'0';hi=p;}
 long ev=0;
 for(long t=0;t<n;t++){int r=tape[p];if(S[s][r]<0){printf("HALT %ld\n",t);return 0;}
  if(s==4&&r==0){ev++;if(ev%every==0){printf("%ld ",t);for(int i=lo;i<=p;i++)putchar('0'+tape[i]);putchar(' ');for(int i=p+1;i<=hi;i++)putchar('0'+tape[i]);putchar('\n');}}
  tape[p]=W[s][r];p+=D[s][r];s=S[s][r];if(p<lo)lo=p;if(p>hi)hi=p;}
 return 0;}
