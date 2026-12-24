// At the last right-end record before each left-end record ("completed rightward sweep"), check that the tape is
//   0^inf P1 ... Pn 1 00 1 B> 0^inf,  Pi = 1^a 00 (10)^k,  a even >= 2,  k >= 1 (k >= 0 for Pn).
// Also counts the near misses: C entering, from the right, a block of ones whose length is 3 mod 4 (halt iff the
// block is preceded by 00), with the number k' of 10 pairs between that block and the block before it.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<23)
static unsigned char t[N];
static const int W[6][2]={{1,1},{1,0},{9,1},{1,0},{0,0},{1,0}};
static const int D[6][2]={{1,1},{-1,1},{0,-1},{-1,-1},{-1,-1},{1,-1}};
static const int S[6][2]={{1,4},{2,0},{-1,3},{0,5},{1,2},{1,1}};
static int lo,hi;
// returns 0 not the shape; 1 shape and all conditions; 2 shape but some a odd; 3 shape but some k = 0 before Pn
static int shape(int p,int s,int *np){
  if(s!=1||t[p]!=0) return 0;
  int i=lo; while(i<p&&t[i]==0)i++;
  int e=p-1; if(e-4<i||t[e]!=1||t[e-1]!=0||t[e-2]!=0||t[e-3]!=1||t[e-4]!=0) return 0;
  e-=4; int res=1,n=0;                       // e = last cell of Pn (a 0)
  while(i<=e){ int a=0; while(i<=e&&t[i]==1){a++;i++;} if(a==0||i+1>e+0&&!(i+1==e+0)) {} 
    if(a==0||i+1>e||t[i]||t[i+1]) return 0; i+=2; int k=0;
    while(i+1<=e&&t[i]==1&&t[i+1]==0){k++;i+=2;}
    n++; if(a%2) res=2; else if(k==0&&i<=e&&res==1) res=3; }
  *np=n; return res;}
int main(int c,char**v){
  long long max=atoll(v[1]);
  int p=N/2,s=0,ps=-1,pr=-1,lastside=0,last=0,lastn=0; lo=hi=p; long long n=0,cnt[4]={0},nm=0,hist[8]={0},cyc=0; int mink=1<<30;
  while(n<max){
    int r=t[p]; if(s==2&&r==0){printf("HALT at step %lld\n",n);return 0;}
    if(s==1&&r==0&&ps==5&&pr==1){ nm++; int q=p-1,k=0; while(t[q]==1&&t[q-1]==0){k++;q-=2;} if(k<mink)mink=k; hist[k<7?k:7]++; }
    ps=s;pr=r; t[p]=W[s][r]; p+=D[s][r]; s=S[s][r]; n++;
    if(p>hi){hi=p; last=shape(p,s,&lastn); lastside=1;}
    else if(p<lo){lo=p; if(lastside==1){cyc++; cnt[last]++; if(last!=1&&hi-lo>200)printf("exception %d at cycle %lld step %lld\n",last,cyc,n);} lastside=-1;}
  }
  printf("steps %lld, tape %d cells, completed rightward sweeps %lld: in the class %lld, not the shape %lld, odd a %lld, k=0 %lld; last one has %d pieces\n",n,hi-lo,cyc,cnt[1],cnt[0],cnt[2],cnt[3],lastn);
  printf("near misses %lld, smallest gap %d;",nm,mink); for(int i=0;i<8;i++)printf(" k'=%d%s: %lld",i,i==7?"+":"",hist[i]); printf("\n");
  return 0;}
