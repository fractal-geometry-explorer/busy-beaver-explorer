/* after_three: what becomes of the single 1 that E>0 1 1 1 0 leaves (lean/ThreeOnes.lean)?  For every left side
   1^WALL 0 0 b1 0 b2 0 ... bk 0 -- blocks of LO..HI ones with single 0s, E on the last 0 -- run the machine until the head
   reaches that 1, and count the states in which it does.  State A there means a halt (F reads the 0 behind it); in all other
   states the single 1 is passed or absorbed without a halt.  "left": the head runs off to the left first.
   usage: after_three K LO HI WALL   (k = 1..K, K at most 9) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 3000
static char*m="1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC";

int run(int*b,int k,int rho,int wall,long*stp){static unsigned char t[2*N];memset(t,0,sizeof t);int p=N-1;for(int i=k-1;i>=0;i--){for(int j=0;j<b[i];j++)t[p--]=1;p--;}p--;for(int j=0;j<wall;j++)t[p--]=1;
 t[N+1]=t[N+2]=t[N+3]=1;for(int i=0;i<12;i++)t[N+5+i]=rho>>i&1;int h=N,q=4;int s1=N+3;for(long i=0;i<200000;i++){int s=t[h];if(q==5&&!s){*stp=i;return 1;}if(h==s1&&i>4){*stp=i;return -(q+1);} char*x=m+7*q+3*s;t[h]=x[0]-48;h+=x[1]=='R'?1:-1;q=x[2]-65;if(h<3||h>2*N-3)return 9;}return 8;}
int main(int c,char**v){int K=atoi(v[1]),lo=atoi(v[2]),hi=atoi(v[3]),W=atoi(v[4]);for(int k=1;k<=K;k++){int b[9];long tot=1;for(int i=0;i<k;i++)tot*=hi-lo+1;long cnt[32]={0};
 for(long w=0;w<tot;w++){long x=w;for(int i=0;i<k;i++){b[i]=lo+x%(hi-lo+1);x/=hi-lo+1;}long st;int r=run(b,k,0xffb,W,&st);cnt[r+10]++;}
 printf("k %d:",k);for(int r=0;r<32;r++)if(cnt[r])printf("  %s:%ld",r==11?"halt":r-10<0?(char*[]){"","A","B","C","D","E","F"}[10-r]:"left",cnt[r]);puts("");}}
