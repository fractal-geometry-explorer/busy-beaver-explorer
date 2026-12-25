// usage: life MAXSTEPS < lines "tape headpos state"; prints fate, steps, tape extent, first 100 cells, hash of the first 3000 cells
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 40000000
static unsigned char t[N]; static char s[4000000];
static const int W[12]={1,1,1,1,1,0,1,1,1,0,1,9},D[12]={1,-1,1,1,1,1,-1,1,1,-1,1,0},S[12]={1,0,2,4,3,3,0,2,5,4,0,0};
int main(int c,char**v){ long mx=atol(v[1]); long h; int q; int O=1000000;
 while(scanf("%3999999s %ld %d",s,&h,&q)==3){ memset(t,0,N); long n=strlen(s); for(long i=0;i<n;i++)t[O+i]=s[i]-'0';
  long p=O+h,k=0,lo=p,hi=O+n; int halt=0;
  for(;k<mx;k++){ int a=2*q+t[p]; if(W[a]==9){halt=1;break;} t[p]=W[a];p+=D[a];q=S[a]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<2||p>N-2)break;}
  long f=0; while(f<N&&!t[f])f++; printf("%s %ld lo%ld hi%ld ",halt?"HALT":"run",k,lo-O,hi-O); for(int i=0;i<atoi(v[2]);i++)putchar('0'+t[f+i]); putchar('\n'); fflush(stdout);} }
