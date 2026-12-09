/* lvis.c: direct run of 1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA from blank; at every step where the head is in A
   on the leftmost visited cell, print "step tokens", tokens: k = word 1^k 0, k^m = m copies, trailing 1^k.
   usage: lvis MAXSTEPS [EVERY] */
#include <stdio.h>
#include <stdlib.h>
#define N (1<<26)
static unsigned char t[N];
static const int W[6][2]={{1,0},{1,0},{0,1},{1,1},{1,0},{0,1}};
static const int Mv[6][2]={{1,1},{-1,-1},{0,-1},{-1,-1},{1,-1},{1,-1}};
static const int Nx[6][2]={{1,4},{2,4},{-1,3},{4,1},{0,5},{3,0}};
static void dump(long lo,long hi){
  long q=lo; long pk=-1,pm=0;
  while(q<=hi){ long k=0; while(q<=hi&&t[q]){k++;q++;} if(q>hi){ if(pm){ if(pm==1)printf(" %ld",pk); else printf(" %ld^%ld",pk,pm);} printf(" 1^%ld",k); pm=0; break;}
    q++; if(k==pk) pm++; else { if(pm){ if(pm==1)printf(" %ld",pk); else printf(" %ld^%ld",pk,pm);} pk=k; pm=1; } }
  if(pm){ if(pm==1)printf(" %ld",pk); else printf(" %ld^%ld",pk,pm);}
  putchar('\n');
}
int main(int c,char**v){
  long long max=atoll(v[1]); long long every=c>2?atoll(v[2]):1, cnt=0;
  long p=N/2,lo=p,hi=p; int s=0; long long i;
  for(i=0;i<max;i++){
    int b=t[p]; int ns=Nx[s][b];
    if(ns<0){printf("HALT %lld\n",i);return 0;}
    if(p==lo && s==0){ if(cnt++%every==0){ printf("%lld",i); dump(lo,hi);} }
    t[p]=W[s][b]; p+=Mv[s][b]; s=ns; if(p<lo)lo=p; if(p>hi)hi=p;
  }
  fprintf(stderr,"visits %lld\n",cnt);
  return 0;
}
