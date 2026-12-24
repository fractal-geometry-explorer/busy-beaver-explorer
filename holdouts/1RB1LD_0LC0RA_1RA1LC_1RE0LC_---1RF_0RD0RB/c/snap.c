/* Run-length snapshots of 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB at chosen ticks.
 * Usage: snap <steps> <tick> [<tick> ...]   (ticks in increasing order)
 * Prints: tick, step, then the lengths of the runs of 1s from the left end to the head;
 * "." is an empty run, so "a . b" is 1^a 00 1^b. Pipe into py/strata.py to fold repeats. */
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){long N=atol(v[1]);static unsigned char t[1<<26];long p=1<<24;int s=0;long mx=p,mn=p;long k=0;int a=2;
 for(long i=0;i<N;i++){int r=t[p];
  switch(s*2+r){
   case 0:t[p]=1;p++;s=1;break;
   case 1:t[p]=1;p--;s=3;break;
   case 2:t[p]=0;
     if(p>=mx){ k++; if(a<c && k==atol(v[a])){a++; printf("%ld %ld ",k,i); int run=0; for(long q=mn;q<=p;q++){ if(t[q])run++; else { if(run)printf("%d ",run); else printf(". "); run=0;} } printf("\n"); if(a>=c) return 0; } }
     p--;s=2;break;
   case 3:t[p]=0;p++;s=0;break;
   case 4:t[p]=1;p++;s=0;break;
   case 5:t[p]=1;p--;s=2;break;
   case 6:t[p]=1;p++;s=4;break;
   case 7:t[p]=0;p--;s=2;break;
   case 8:printf("HALT %ld\n",i);return 0;
   case 9:t[p]=1;p++;s=5;break;
   case 10:t[p]=0;p++;s=3;break;
   case 11:t[p]=0;p++;s=1;break;}
  if(p>mx)mx=p;
  if(p<mn)mn=p;}
}
