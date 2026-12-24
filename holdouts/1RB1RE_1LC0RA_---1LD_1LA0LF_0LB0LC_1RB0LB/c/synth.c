// Synthetic tapes in the class of completed rightward sweeps:
//   0^inf P1 ... Pn 1 00 1 B> 0^inf,  Pi = 1^a 00 (10)^k,  a even, k >= 1 (k >= 0 for Pn).
// Runs each for a step budget and reports the halts and where the head is when it halts.
// usage: synth exhaustive n amax kmax steps | synth random n trials steps seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<18)
static const int W[6][2]={{1,1},{1,0},{9,1},{1,0},{0,0},{1,0}};
static const int D[6][2]={{1,1},{-1,1},{0,-1},{-1,-1},{-1,-1},{1,-1}};
static const int S[6][2]={{1,4},{2,0},{-1,3},{0,5},{1,2},{1,1}};
static unsigned char t[N];
static long long halts,notleft,maxh;
static void run(int n,const int*as,const int*ks,long long lim){
  memset(t,0,N); int p=N/2,lo=p;
  for(int i=0;i<n;i++){for(int j=0;j<as[i];j++)t[p++]=1; p+=2; for(int j=0;j<ks[i];j++){t[p]=1;p+=2;}}
  t[p]=1; t[p+3]=1; p+=4; int s=1; long long st=0;
  while(st<lim){ int r=t[p]; if(s==2&&r==0){halts++; if(st>maxh)maxh=st; if(p!=lo)notleft++; return;}
    t[p]=W[s][r]; p+=D[s][r]; s=S[s][r]; st++; if(p<lo)lo=p; if(p<8||p>N-8)return; }
}
int main(int c,char**v){
  int as[64],ks[64]; int n=atoi(v[2]); long long total=0;
  if(v[1][0]=='e'){ int na=atoi(v[3])/2,nk=atoi(v[4]),base=na*nk; long long lim=atoll(v[5]); total=1; for(int i=0;i<n;i++)total*=base;
    for(long long code=0;code<total;code++){ long long x=code; for(int i=0;i<n;i++){int d=x%base;x/=base; as[i]=2*(d%na)+2; ks[i]=d/na+(i<n-1);} run(n,as,ks,lim);} }
  else { total=atoll(v[3]); long long lim=atoll(v[4]); srand(atoi(v[5]));
    for(long long tr=0;tr<total;tr++){ for(int i=0;i<n;i++){as[i]=2*(1+rand()%8); ks[i]=(i<n-1)+rand()%8;} run(n,as,ks,lim);} }
  printf("%s, %d pieces: %lld tapes, %lld halt (latest after %lld steps), %lld of the halts not on the leftmost cell ever visited\n",v[1],n,total,halts,maxh,notleft);
  return 0;}
