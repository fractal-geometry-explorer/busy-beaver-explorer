// Which walls make 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC halt within one bounce?
// Random walls of up to MAXN blocks of 1s with single 0s between them, then the final 11, with E on the
// blank after it.  Most blocks are 1, 5 or 9 long; the irregular ones are 2, 6 or 10 long (KIND 2) or of
// any length up to 12 (KIND 0).  Counts the halts by the number of irregular blocks.
//   gcc -O2 -o haltwalls haltwalls.c && ./haltwalls WALLS SEED KIND MAXN      e.g. 5000000 1 2 16   (half a minute)
#include "bounce.c"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){ long N=atol(v[1]); srand48(atol(v[2])); int cls=atoi(v[3]),maxn=atoi(v[4]),shown=0; static uint8_t t[4000]; long W[10]={0},Hh[10]={0};
 for(long k=0;k<N;k++){ int n=5+lrand48()%(maxn-4),b[64],ns=0; int want=1+lrand48()%6; long p=300; memset(t,0,sizeof t);
  for(int i=0;i<n;i++){ b[i]=1+4*(lrand48()%3)*(lrand48()%2); if(lrand48()%n<want){ if(cls==2)b[i]=2+4*((lrand48()%3)*(lrand48()%2)); else b[i]=1+lrand48()%12; } if(b[i]%4!=1)ns++; for(int j=0;j<b[i];j++)t[p++]=1; p++; }
  t[p]=t[p+1]=1; p+=2; if(ns>8)ns=8; W[ns]++;
  long o[3]; int r=bounce(t,4000,p,100000000,o);
  if(r==1){ Hh[ns]++; if(shown++<14&&n<13){ for(int i=0;i<n;i++)printf("%d ",b[i]); printf("2  (halts after %ld)\n",o[0]); } } }
 for(int i=0;i<9;i++)printf("blocks not 4a+1: %d%s  walls %ld  halt %ld\n",i,i==8?"+":"",W[i],Hh[i]); }
