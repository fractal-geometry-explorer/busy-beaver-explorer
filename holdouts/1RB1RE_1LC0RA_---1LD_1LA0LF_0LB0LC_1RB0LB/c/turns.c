// Halts by turn number, from random tapes in the class of completed rightward sweeps (n even pieces).
// "inside": the halt is 3 or more cells from the leftmost cell visited.  usage: turns n maxtapes turns seed seconds
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define N 16384
static const int W[6][2]={{1,1},{1,0},{9,1},{1,0},{0,0},{1,0}};
static const int D[6][2]={{1,1},{-1,1},{0,-1},{-1,-1},{-1,-1},{1,-1}};
static const int S[6][2]={{1,4},{2,0},{-1,3},{0,5},{1,2},{1,1}};
static unsigned char t[N];
int main(int c,char**v){int n=atoi(v[1]),TT=atoi(v[3]);long T=atol(v[2]);srand(atoi(v[4]));long tc[4096]={0},hi_[4096]={0},he[4096]={0};
 for(long q=0;q<T&&(q%16||clock()<(clock_t)atoi(v[5])*CLOCKS_PER_SEC);q++){memset(t,0,N);int p=N/2-300,lo=p,hi;for(int i=0;i<n;i++){int a=2*(1+rand()%9),k=(i<n-1)+rand()%9;for(int j=0;j<a;j++)t[p++]=1;p+=2;for(int j=0;j<k;j++){t[p]=1;p+=2;}}
  t[p]=1;t[p+3]=1;p+=4;hi=p;int s=1,side=1,tn=0;long z=0;while(tn<TT){int r=t[p];
   if(s==2&&!r){if(p-lo<3)he[tn]++;else{hi_[tn]++;printf("I turn %d fromL %d fromR %d last tape-right ",tn,p-lo,hi-p);for(int i=p-1;i<=hi&&i<p+90;i++)putchar(48+t[i]);puts("");}break;}
   t[p]=W[s][r];p+=D[s][r];s=S[s][r];z++;if(p<lo){lo=p;if(side>0){tc[tn]++;tn++;}side=-1;}else if(p>hi){hi=p;side=1;}}}
 long a=0,b=0,e=0;for(int i=0;i<TT;i++){if(i<8)printf("turn %d: %ld turns, inside %ld, end %ld\n",i,tc[i],hi_[i],he[i]);else{a+=tc[i];b+=hi_[i];e+=he[i];}}printf("SETTLED turns>=8: %ld turns, inside %ld, end %ld\n",a,b,e);}
