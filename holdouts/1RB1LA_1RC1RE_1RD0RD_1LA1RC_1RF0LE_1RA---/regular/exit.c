// after a turned sweep: from "X marks | rest" lines "tape headpos state B": run until the head reaches cell B; print steps, state, tape left of B
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 4000000
static unsigned char t[N]; static char s[2000000];
static const int W[12]={1,1,1,1,1,0,1,1,1,0,1,9},D[12]={1,-1,1,1,1,1,-1,1,1,-1,1,0},S[12]={1,0,2,4,3,3,0,2,5,4,0,0};
int main(int c,char**v){ long mx=atol(v[1]); long h,B; int q; int O=1000;
 while(scanf("%1999999s %ld %d %ld",s,&h,&q,&B)==4){ memset(t,0,N); long n=strlen(s); for(long i=0;i<n;i++)t[O+i]=s[i]-'0';
  long p=O+h,k=0; int f=1; for(;k<mx&&p<O+B&&p>1;k++){ int a=2*q+t[p]; if(W[a]==9){f=0;break;} t[p]=W[a];p+=D[a];q=S[a]; }
  long a=0; while(!t[a])a++; printf("%s %ld %c ",f?(k<mx?"exit":"long"):"HALT",k,'A'+q); for(;a<O+B;a++)putchar('0'+t[a]); putchar('\n');} }
