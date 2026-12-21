// plain TM simulation (no acceleration) of 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA from a config file:
// line1 = left part (left to right), line2 = state letter, line3 = scanned symbol, line4 = right part (left to right)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  long long maxsteps=atoll(argv[2]); FILE*f=fopen(argv[1],"r");
  static char buf[4][1<<22]; for(int i=0;i<4;i++){ if(!fgets(buf[i],1<<22,f)) buf[i][0]=0; buf[i][strcspn(buf[i],"\n")]=0;}
  long long N=1LL<<31; unsigned char*t=calloc(N,1); long long off=N/2;
  long long ll=strlen(buf[0]); for(long long i=0;i<ll;i++) t[off-ll+i]=buf[0][i]-'0';
  long long p=off; t[p]=buf[2][0]-'0'; long long rl=strlen(buf[3]); for(long long i=0;i<rl;i++) t[p+1+i]=buf[3][i]-'0';
  int s=buf[1][0]-'A';
  // table: write, move(+1 R / -1 L), next ; -1 = halt
  int W[6][2]={{1,0},{1,-1},{0,1},{0,0},{0,0},{1,0}};
  int M[6][2]={{1,-1},{1,0},{-1,1},{1,1},{1,-1},{-1,-1}};
  int Q[6][2]={{1,0},{2,-1},{3,3},{1,4},{5,3},{5,0}};
  long long lo=p-ll, hi=p+rl;
  for(long long st=0;st<maxsteps;st++){
    int b=t[p]; if(Q[s][b]<0){ printf("HALT after %lld steps at offset %lld (state %c)\n",st,p-off,'A'+s); return 0;}
    t[p]=W[s][b]; p+=M[s][b]; s=Q[s][b];
    if(p<lo)lo=p; if(p>hi)hi=p;
    if(p<=0||p>=N-1){printf("tape overflow after %lld\n",st);return 1;}
  }
  printf("no halt in %lld steps; span %lld..%lld\n",maxsteps,lo-off,hi-off); return 0;
}
