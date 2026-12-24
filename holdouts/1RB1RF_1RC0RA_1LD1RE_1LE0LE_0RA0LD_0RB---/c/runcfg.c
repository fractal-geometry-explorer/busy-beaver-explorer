/* runcfg.c: does a given tape halt?
 *   runcfg NSTEPS < file     each line "L R": the cells left of the head, then the cells from the head on (- for
 *   none), blank tape beyond, head in state A.  Prints "HALT cfg INDEX at STEP" for each line that halts within
 *   NSTEPS steps, and the totals on stderr. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<20)
static unsigned char tape[N];static char L[200000],R[200000];
/* The table of 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- (states A..F = 0..5; S = -1 is the halt F1). */
int W[6][2]={{1,1},{1,0},{1,1},{1,0},{0,0},{0,0}};
int D[6][2]={{1,1},{1,1},{-1,1},{-1,-1},{1,-1},{1,0}};
int S[6][2]={{1,5},{2,0},{3,4},{4,4},{0,3},{1,-1}};
int main(int c,char**v){long n=atol(v[1]);long idx=0,halts=0;
 while(scanf("%s %s",L,R)==2){memset(tape,0,N);int p=N/2;int ll=strlen(L);for(int i=0;i<ll;i++)tape[p-ll+i]=L[i]-'0';
  for(int i=0;R[i];i++)if(R[i]!='-')tape[p+i]=R[i]-'0';int s=0;long t;
  for(t=0;t<n;t++){int r=tape[p];if(S[s][r]<0){printf("HALT cfg %ld at %ld\n",idx,t);halts++;break;}
   tape[p]=W[s][r];p+=D[s][r];s=S[s][r];if(p<8||p>N-8){printf("OOB %ld\n",idx);break;}}
  idx++;}
 fprintf(stderr,"%ld configs, %ld halts\n",idx,halts);return 0;}
