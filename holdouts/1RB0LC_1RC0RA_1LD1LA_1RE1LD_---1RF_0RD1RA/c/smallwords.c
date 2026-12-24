// smallwords: every word of up to NB blocks of length 1..ML with the clock attached (README, "What the halt needs").
// usage: smallwords NB ML STEPS MAXDIGITS
// exhaustive: all words of up to NB blocks with lengths 1..ML, then the clock with g digits (all values); A on last cell
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<15)
static unsigned char t[N];
static const int wr[6][2]={{1,0},{1,0},{1,1},{1,1},{0,1},{0,1}}, mv[6][2]={{1,-1},{1,1},{-1,-1},{1,-1},{0,1},{1,1}}, nx[6][2]={{1,2},{2,0},{3,0},{4,3},{-1,5},{3,0}};
int main(int c,char**v){ int NB=atoi(v[1]), ML=atoi(v[2]); long T=atol(v[3]); int maxg=atoi(v[4]); long total=0,halts=0,hops=0; int shown=0;
 for(int nb=1;nb<=NB;nb++){ long cnt=1; for(int i=0;i<nb;i++)cnt*=ML;
  for(long code=0;code<cnt;code++) for(int ng=0;ng<=maxg;ng++) for(int val=0;val<(1<<ng);val++){
   memset(t,0,N); int p=N/2; long cc=code; char desc[300]; int dl=0;
   for(int i=0;i<nb;i++){ int len=1+cc%ML; cc/=ML; dl+=sprintf(desc+dl,"%d ",len); for(int j=0;j<len;j++)t[p++]=1; t[p++]=0; }
   p--; int head=p-1; t[p++]=1;t[p++]=0;t[p++]=1;t[p++]=0; for(int g=0;g<ng;g++){ int b=(val>>g)&1; t[p++]=1;t[p++]=1;t[p++]=1;t[p++]=!b; }
   t[p++]=1;t[p++]=1;t[p++]=1;t[p++]=0;t[p++]=1;t[p++]=0;t[p++]=1;t[p++]=0;
   int s=0; p=head; long n; int halted=0; int hop=0; for(n=0;n<T;n++){ int b=t[p]; if(s==4&&b==0){halted=1;break;} if(s==5&&b==0)hop++; t[p]=wr[s][b]; int d=mv[s][b]; s=nx[s][b]; p+=d; if(p<8||p>N-8)break; }
   total++; hops+=hop; if(halted){halts++; if(shown++<10)printf("HALT after %ld: %s| %d digits value %d\n",n,desc,ng,val);} } }
 printf("words up to %d blocks of length <= %d, clocks up to %d digits: %ld cases, %ld halts, %ld F-on-0 steps\n",NB,ML,maxg,total,halts,hops); }
