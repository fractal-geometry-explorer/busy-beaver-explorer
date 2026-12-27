// left-DFA direct FAR check. stdin: n, then n lines "d0 d1"; state 0 = blank-left start (d0 of 0 must be 0)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static const char*TM[]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
int main(){int n;if(scanf("%d",&n)!=1)return 1;vector<array<int,2>>D(n);for(auto&x:D)scanf("%d %d",&x[0],&x[1]);
 int S=6*n+1,H=6*n,W=(S+63)/64;vector<u64>T[2];T[0].assign((size_t)S*W,0);T[1]=T[0];
 auto set=[&](int a,int r,int b){T[r][(size_t)a*W+b/64]|=1ull<<(b%64);};
 set(H,0,H);set(H,1,H);struct Ru{int q,r,w,t;};vector<Ru>L;
 for(int q=0;q<6;q++)for(int r=0;r<2;r++){const char*p=TM[q]+3*r;if(p[0]=='-'){for(int i=0;i<n;i++)set(6*i+q,r,H);continue;}
  int w=p[0]-'0',t=p[2]-'A';if(p[1]=='R')for(int i=0;i<n;i++)set(6*i+q,r,6*D[i][w]+t);else L.push_back({q,r,w,t});}
 bool ch=true;int it=0;while(ch){ch=false;it++;for(auto&l:L)for(int i=0;i<n;i++)for(int b=0;b<2;b++){
   u64*dst=&T[l.r][(size_t)(6*D[i][b]+l.q)*W];u64*mid=&T[b][(size_t)(6*i+l.t)*W];
   for(int k=0;k<W;k++){u64 m=mid[k];while(m){int s=k*64+__builtin_ctzll(m);m&=m-1;u64*src=&T[l.w][(size_t)s*W];for(int j=0;j<W;j++)if(src[j]&~dst[j]){dst[j]|=src[j];ch=true;}}}}}
 vector<char>v(S,0);queue<int>Q;Q.push(0);v[0]=1;while(!Q.empty()){int s=Q.front();Q.pop();for(int b=0;b<S;b++)if(T[0][(size_t)s*W+b/64]>>(b%64)&1)if(!v[b]){v[b]=1;Q.push(b);}}
 printf("n=%d iterations %d: %s\n",n,it,v[H]?"inconclusive":"NON-HALTING PROVED");return v[H];}
