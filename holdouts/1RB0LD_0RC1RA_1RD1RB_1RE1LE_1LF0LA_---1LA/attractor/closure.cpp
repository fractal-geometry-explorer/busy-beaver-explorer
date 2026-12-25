// ./closure AUTOMATON n K stop SHAPES : AUTOMATON from signals.py, SHAPES from shapes.cpp (n <= 24)
// closure of n-cell left shapes under the signal adversary; region K>=n (cells n..K-1 free)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;typedef long long ll;
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
int wr[6][2],mv[6][2],nx[6][2];
int main(int c,char**v){ifstream f(v[1]);int n=atoi(v[2]),K=atoi(v[3]);int stop=atoi(v[4]);int ns;f>>ns;vector<array<vector<pair<int,int>>,6>> A(ns);{int a,o,i,b;while(f>>a>>o>>i>>b)A[a][o].push_back({i,b});}
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*q=T[s]+3*r;wr[s][r]=q[0]-'0';mv[s][r]=q[1]=='R'?1:-1;nx[s][r]=q[0]=='-'?-1:q[2]-'A';}
 set<pair<int,u64>> S;vector<pair<int,u64>> W;vector<int> gen;{ifstream h(v[5]);string l;while(h>>l){u64 y=0;for(int j=0;j<n;j++)y|=(u64)(l[1+j]-'0')<<j;if(S.insert({l[0]-'A',y}).second)W.push_back({l[0]-'A',y});}}
 size_t s0=S.size();gen.assign(s0,0);unordered_set<u64> seen;seen.reserve(1<<22);struct X{u64 t;int a,o,g;};vector<X> q;ll halts=0;int hg=0;string he;
 auto run=[&](u64 t,int p,int s,int a,int g){u64 t0=t;int s1=s;while(true){if(p>=K){u64 k=(t*ns+a)*6+s;if(seen.insert(k).second)q.push_back({t,a,s,g});return;}
   if(p<0){u64 x=(t<<1)&((1ull<<n)-1);if(S.insert({s,x}).second){W.push_back({s,x});gen.push_back(g+1);}return;}
   int r=t>>p&1;if(nx[s][r]<0){if(!halts++){hg=g;he=string(1,'A'+s1);for(int j=0;j<K;j++)he+='0'+(t0>>j&1);}return;}t=(t&~(1ull<<p))|((u64)wr[s][r]<<p);p+=mv[s][r];s=nx[s][r];}};
 size_t i=0,w=0;while((w<W.size()||i<q.size())&&q.size()<60000000&&!(stop&&halts)){ if(i<q.size()){X x=q[i++];for(auto&e:A[x.a][x.o])run(x.t,K-1,e.first,e.second,x.g);}
   else{auto k=W[w];int g=gen[w++];for(u64 h=0;h<(1ull<<(K-n));h++)run(k.second|(h<<n),0,k.first,0,g);}}
 printf("%s n=%d K=%d: shapes %zu -> %zu (done %zu, last gen %d) configs %zu halts %lld gen %d at %s\n",v[1],n,K,s0,S.size(),w,gen.back(),q.size(),halts,hg,he.c_str());}
