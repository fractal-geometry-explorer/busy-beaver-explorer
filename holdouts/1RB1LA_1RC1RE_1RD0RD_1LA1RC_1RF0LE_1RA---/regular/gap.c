/* One run for all gaps.  usage: gap GMAX CAP < file with two lines: LEFT (tape right after a stopped collapse up to the end of the
   first mark, head on the last cell, state E, is given as "tape headpos") and RIGHT (what stands right of the gap).
   The run on LEFT and blank tape is the same for every gap until the head first reaches the cell where RIGHT begins.
   At that moment the run is copied, RIGHT is written down, and the copy goes on until the head leaves RIGHT to the right.
   Prints one line per run of equal outcomes: first gap, last gap (words), outcome, most and least steps after the contact. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int W[12]={1,1,1,1,1,0,1,1,1,0,1,9},D[12]={1,-1,1,1,1,1,-1,1,1,-1,1,0},S[12]={1,0,2,4,3,3,0,2,5,4,0,0};
static char L[100000],R[100000];
int main(int c,char**v){ long G=atol(v[1]),cap=atol(v[2]),h; int pr=c>3; if(scanf("%99999s %ld %99999s",L,&h,R)!=3)return 1;
 long O=4096,l=strlen(L),r=strlen(R),N=O+l+6*G+r+4096; unsigned char*t=calloc(N,1),*u=malloc(N);
 for(long i=0;i<l;i++)t[O+i]=L[i]-'0'; long p=O+h,k=0; int q=4; char last=0; long a=0,mx=0,mn=0;
 for(long g=2;g<=G+1;g++){ long B=O+l+6*g-7; char o='?'; long j=0;
  if(g<=G){ while(p<B){ int x=2*q+t[p]; if(W[x]==9){printf("the run on blank tape halts, step %ld, before gap %ld\n",k,g);return 0;} t[p]=W[x];p+=D[x];q=S[x];k++; }
   memcpy(u,t,B); for(long i=0;i<r;i++)u[B+i]=R[i]-'0'; long P=p,E=B+r; int Q=q;
   for(;j<cap&&P<E&&P>=0;j++){ int x=2*Q+u[P]; if(W[x]==9)break; u[P]=W[x];P+=D[x];Q=S[x]; }
   o= P>=E? 'A'+Q : j>=cap? '?' : P<0? '<':'H'; }
  if(pr)printf("g %ld %c contact at %ld, then %ld\n",g,o,k,j);
  if(o!=last||g>G){ if(last)printf("%ld to %ld: %c, %ld to %ld steps after the contact\n",a,g-1,last,mn,mx); last=o;a=g;mx=mn=j; }
  if(j>mx)mx=j; if(j<mn)mn=j; if(g%4096==0)fflush(stdout); }
 printf("run on blank tape: %ld steps\n",k); }
