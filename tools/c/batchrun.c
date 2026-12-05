/* batchrun: run one machine from many finite tapes.
 *
 *   batchrun MACHINE STATE MAXSTEPS  < lines "CELLS OFFSET"
 *
 * Each input line is a tape (a string of 0s and 1s, blank beyond) and the head's offset in it (it may be the cell
 * just past the end).  For each line prints "HALT k" (the halting transition is step k + 1, bbchallenge count) or
 * "RUN MAXSTEPS".  Used by the shape screens of the converting-region machines (holdouts/1RB1RF_1LC0LF_..., 1RB1RF_1LC1RD_...).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  const char*M=argv[1]; int st=argv[2][0]-'A'; long long maxs=atoll(argv[3]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3; if(p[0]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
  static char buf[1<<24]; 
  while(1){
    if(scanf("%s",buf)!=1) break;
    long long hoff; if(scanf("%lld",&hoff)!=1) break;
    long long L=strlen(buf); long long N=L+ (1<<22); unsigned char*t=calloc(N,1); long long base=(1<<21);
    for(long long i=0;i<L;i++) t[base+i]=buf[i]-'0';
    long long pos=base+hoff; int s=st; long long k=0; int halted=0;
    while(k<maxs){ if(pos<=0||pos>=N-1){printf("OOB %lld\n",k);break;}
      int r=t[pos]; if(ns[s][r]<0){halted=1;break;}
      t[pos]=nw[s][r]; pos+=mv[s][r]; s=ns[s][r]; k++; }
    if(halted) printf("HALT %lld\n",k); else if(k>=maxs) printf("RUN %lld\n",k);
    fflush(stdout); free(t);
  }
}
