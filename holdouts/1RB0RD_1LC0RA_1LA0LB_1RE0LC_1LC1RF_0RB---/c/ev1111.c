/* ev1111.c: run a table from blank tape in a given start state; at every event (state A on the leftmost visited
 * cell) look for 1111 anywhere on the tape.  ./ev1111 TABLE STARTSTATE STEPS  (for the trio: the R03 tables, start C) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  char*m=argv[1]; int s=argv[2][0]-'A'; long long N=atoll(argv[3]);
  int w[6][2],mv[6][2],nx[6][2];
  for(int q=0;q<6;q++)for(int r=0;r<2;r++){char*t=m+q*7+r*3; if(t[0]=='-'){nx[q][r]=-1;continue;} w[q][r]=t[0]-'0';mv[q][r]=t[1]=='R'?1:-1;nx[q][r]=t[2]-'A';}
  long L=1L<<24; unsigned char*tp=calloc(L,1); long p=L/2,lo=p,hi=p; long long ev=0,bad=0;
  for(long long i=0;i<N;i++){
    if(s==0&&p<=lo){ ev++; int run=0; for(long x=lo;x<=hi;x++){ run=tp[x]?run+1:0; if(run>=4){ bad++; if(bad<=5) printf("1111 at event %lld step %lld pos %ld\n",ev,i,x-lo); break;} } }
    int r=tp[p]; if(nx[s][r]<0){printf("HALT %lld\n",i);return 0;}
    tp[p]=w[s][r]; p+=mv[s][r]; s=nx[s][r]; if(p<lo)lo=p; if(p>hi)hi=p;
  }
  printf("events %lld with1111 %lld width %ld\n",ev,bad,hi-lo);
}
