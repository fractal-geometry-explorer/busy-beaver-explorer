// fallrate.cpp: how often the block loses 1, 2, ... words in a row on uniformly random tapes (300 random pairs, block of 7 words).
// usage: fallrate SEED SECONDS ; prints the number of tapes, then how many lost at least 1, 2, ... 7 in a row
#include <bits/stdc++.h>
using namespace std; static char w[400]; struct X{}; static bool bad; 
static int call(int i,int x){ if(i==0){bad=true;return 0;} char&c=w[i-1]; if(!c){c=1;return x;} int r; if(x==0){r=call(i-1,0); if(r)goto z; r=call(i-1,1);} else r=call(i-1,0); if(!r){c=0;return 0;} r=call(i-1,0); if(!r){c=1;return 1;} z: r=call(i-1,0); c=1; if(r)bad=true; return 0;}
int main(int a,char**v){ mt19937_64 g(atoi(v[1])); double sec=atof(v[2]); auto t0=chrono::steady_clock::now(); long n=0,c[9]={0}; const int N=300;
 while(true){ if((n&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>sec)break; n++; for(int i=0;i<N;i+=60){uint64_t b=g(); for(int j=0;j<60;j++)w[i+j]=(b>>j)&1;} int m=N; if(w[N-1]&&w[N-2]&&!w[N-3]&&!w[N-4])w[N-4]=1; for(int k=0;k<7;k++){w[m]=0;w[m+1]=0;w[m+2]=1;w[m+3]=1;m+=4;} int k=7; bad=false; int l=0;
  while(l<7){ w[m++]=1; if(call(m,0))bad=true; w[m++]=1; if(bad)break; int e=m,q=0; while(e>=4&&w[e-1]&&w[e-2]&&!w[e-3]&&!w[e-4])e-=4,q++; if(q>=k)break; k=q; l++; c[l]++; } }
 printf("%ld",n); for(int i=1;i<8;i++)printf(" %ld",c[i]); puts(""); }
