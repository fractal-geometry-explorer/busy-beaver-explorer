/* frontrun: B-right moments of a counter whose end is an advancing front.
 *
 *   frontrun MACHINE START STOP
 *
 * Runs MACHINE from blank.  After step START, waits until the head comes within 300 cells of the left end of the
 * tape, then prints every moment at which the head, in state B, stands further right than it has been since then
 * (a new maximum), as "STEP c^n c^n ... B>x" with the tape left of the head run-length coded.  Used for the
 * overflow excursion of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA (py/excursion.py).
 */
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  const char*M=argv[1]; long long S=atoll(argv[2]),E=atoll(argv[3]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3; if(p[0]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;ns[s][r]=p[2]-'A';}
  long long N=1LL<<25; unsigned char*t=calloc(N,1); long long pos=N/2,lo=pos,hi=pos; int st=0; long long k=0;
  int armed=0; long long mx=0;
  while(k<E){
    int r=t[pos]; if(ns[st][r]<0){printf("HALT %lld\n",k);return 0;}
    t[pos]=nw[st][r]; pos+=mv[st][r]; st=ns[st][r]; k++;
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(k<S) continue;
    if(!armed){ if(pos-lo<300){armed=1;mx=pos;} continue;}
    if(pos<=mx) continue;
    mx=pos;
    if(st!=1) continue;
    printf("%lld",k);
    long long j=lo;
    while(j<pos){ long long e=j; while(e<pos&&t[e]==t[j])e++; printf(" %d^%lld",t[j],e-j); j=e; }
    printf(" B>%d\n",t[pos]);
  }
  return 0;
}
