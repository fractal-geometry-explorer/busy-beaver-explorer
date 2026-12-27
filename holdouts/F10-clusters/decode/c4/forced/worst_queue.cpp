#include "forced.h"
#include <chrono>
// autonomous run from a clean queue with chosen payoffs: blocks T_j (j=0..L-1), reservoir r. find worst min payoff over GEN*L visits
static int sim(const vector<int>&T,int r,int vis,int&first){Q q;int L=T.size();vector<P>v;for(int j=0;j<L;j++){int n=2*T[j]-1-6*j;if(j)n-=2;if(n<1)n=1;v.push_back({n,2});v.push_back({1,2});}for(int i=0;i<r;i++)v.push_back({3,2});v.push_back({3,INF});for(size_t i=v.size();i-->0;)q.R.push_back(v[i]);
 int mn=1<<30;first=-1;for(int i=0;i<vis;i++){int f=q.front();if(f<0){first=i;return 0;}if(f<mn){mn=f;first=i;}q.pop();q.trips(f);}return mn;}
int main(int c,char**v){int m=atoi(v[1]),A=atoi(v[2]);double sec=atof(v[3]);mt19937 g(atoi(v[4]));int L=(m+2)/3;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 int best=1<<30;vector<int>bT;int bf=0,br=0;long n=0;while(el()<sec){vector<int>T(L);for(int j=0;j<L;j++)T[j]=max(3*j+2,m-A+(int)(g()%(2*A+1)));int r=g()%12,f;int cur=sim(T,r,8*m,f);int st=0;
  while(el()<sec&&st<600){auto U=T;int rr=g()%12==0?g()%12:r;int k=1+g()%3;while(k--)U[g()%L]=m-A+(int)(g()%(2*A+1));for(int j=0;j<L;j++)U[j]=max(U[j],3*j+2);int x=sim(U,rr,8*m,f);n++;if(x<=cur){if(x<cur)st=0;else st++;cur=x;T=U;r=rr;}else st++;if(x<best){best=x;bT=U;bf=f;br=rr;}}}
 printf("m %d sizes within %d of m: worst later payoff %d (visit %d, %d blocks, reservoir %d) from %ld runs; queue:",m,A,best,bf,L,br,n);for(int t:bT)printf(" %d",t);puts("");}
