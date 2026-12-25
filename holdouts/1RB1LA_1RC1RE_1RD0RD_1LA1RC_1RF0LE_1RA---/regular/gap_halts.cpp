// What an untouched random row behind a gap does after a collapse.  Start: state E on the left edge, GAP zeros, then an endless random row of
// pairs (one free cell, one 1), free cells at even or odd heights.  A run ends when it halts, when the head reaches a free cell in C on the
// grid (it then runs over the whole row: lean/AnyRow.lean), or at the step limit.  A parity where every row is crossed is not printed.
// usage: gap_halts SEED SECONDS_PER_GAP STEP_LIMIT GAP...
#include <bits/stdc++.h>
using namespace std;
static const char*TM[]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
int main(int a,char**v){mt19937_64 g(atoi(v[1]));double sec=atof(v[2]);long LIM=atof(v[3]);static signed char t[2000000];const int O=600000;int W[6][2],Dd[6][2],N[6][2];for(int x=0;x<6;x++)for(int b=0;b<2;b++){const char*s=TM[x]+3*b;W[x][b]=s[0]-'0';Dd[x][b]=s[1]=='R'?1:-1;N[x][b]=s[0]=='-'?-1:s[2]-'A';}
 for(int i=4;i<a;i++){int m=atoi(v[i]);for(int par=0;par<2;par++){long n=0,h=0,cr=0,un=0,hs=0;clock_t t0=clock();while(clock()-t0<sec*CLOCKS_PER_SEC/2&&n<200000){int lo=O,p=O,q=4,sz=O+1+m;memset(t+O,0,m+2);long s=0;int r=0;
   while(1){if(p>=sz){bool fr=((sz-O)&1)==par;if(fr&&q==2&&((sz-lo)&1)==0){r=1;break;}if(sz>O+1000000)break;t[sz++]=fr?(g()>>20&1):1;continue;}
    if(p<lo){lo=p;t[p]=0;if(lo<9)break;}int b=t[p],nx=N[q][b];if(nx<0){r=2;break;}t[p]=W[q][b];p+=Dd[q][b];q=nx;if(++s>LIM)break;}
   n++;if(r==1)cr++;else if(r==2){h++;hs=max(hs,s);}else un++;}
  if(n&&!(cr==n))printf("gap %d %s: rows %ld halt %ld crossed %ld unfinished %ld | halts among finished %.3f, latest at step %ld\n",m,par?"odd":"even",n,h,cr,un,cr+h?(double)h/(cr+h):-1.,hs);}}}
