// ./closure2 AUTOMATON n K FACTORS SHAPES [OUT] : closure of n-cell left shapes (attractor/closure.cpp), with the cells n..K-1 words whose k-windows are all in FACTORS
// (a file of all 2^12 words of 12 cells makes them free) and the crossings at cell K restricted by AUTOMATON (sigreal.cpp, sigall.cpp, fallback.py).
// Prints the number of exits the automaton has no answer for: the closure drops them, so the list also constrains the left side.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;typedef long long ll;
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
int wr[6][2],mv[6][2],nx[6][2];
int main(int argc,char**v){ifstream f(v[1]);int n=atoi(v[2]),K=atoi(v[3]);int ns;f>>ns;vector<array<vector<pair<int,int>>,6>> A(ns);{int a,o,i,b;while(f>>a>>o>>i>>b)A[a][o].push_back({i,b});}
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*q=T[s]+3*r;wr[s][r]=q[0]-'0';mv[s][r]=q[1]=='R'?1:-1;nx[s][r]=q[0]=='-'?-1:q[2]-'A';}
 set<string> FS;int k=0;{ifstream h(v[4]);string l;while(h>>l){FS.insert(l);k=l.size();}}
 int M=K-n;vector<u64> words; // bit j = cell n+j
 function<void(string)> dfs=[&](string w){if((int)w.size()==M){u64 y=0;for(int j=0;j<M;j++)y|=(u64)(w[j]-'0')<<j;words.push_back(y);return;}
   for(char b:{'0','1'}){string x=w+b;if((int)x.size()>=k&&!FS.count(x.substr(x.size()-k)))continue;dfs(x);}};
 dfs("");fprintf(stderr,"%zu free words of %d cells (k=%d)\n",words.size(),M,k);
 set<pair<int,u64>> S;vector<pair<int,u64>> W;vector<int> gen;{ifstream h(v[5]);string l;while(h>>l){u64 y=0;for(int j=0;j<n;j++)y|=(u64)(l[1+j]-'0')<<j;if(S.insert({l[0]-'A',y}).second)W.push_back({l[0]-'A',y});}}
 size_t s0=S.size();gen.assign(s0,0);unordered_set<u64> seen;seen.reserve(1<<22);struct X{u64 t;int a,o,g;};vector<X> q;ll halts=0,unm=0;set<int> um;int hg=0;string he;
 auto key=[&](u64 t,int a,int s){u64 h=t*0x9E3779B97F4A7C15ull^((u64)a*6+s)*0xC2B2AE3D27D4EB4Full;return h;};
 auto run=[&](u64 t,int p,int s,int a,int g){u64 t0=t;int s1=s;while(true){if(p>=K){if(seen.insert(key(t,a,s)).second)q.push_back({t,a,s,g});return;}
   if(p<0){u64 x=(t<<1)&((1ull<<n)-1);if(S.insert({s,x}).second){W.push_back({s,x});gen.push_back(g+1);}return;}
   int r=t>>p&1;if(nx[s][r]<0){if(!halts++){hg=g;he=string(1,'A'+s1);for(int j=0;j<K;j++)he+='0'+(t0>>j&1);}return;}t=(t&~(1ull<<p))|((u64)wr[s][r]<<p);p+=mv[s][r];s=nx[s][r];}};
 size_t i=0,w=0;while((w<W.size()||i<q.size())&&q.size()<200000000){ if(i<q.size()){X x=q[i++];if(A[x.a][x.o].empty())unm++,um.insert(x.a*6+x.o);for(auto&e:A[x.a][x.o])run(x.t,K-1,e.first,e.second,x.g);}
   else{auto kk=W[w];int g=gen[w++];for(u64 h:words)run(kk.second|(h<<n),0,kk.first,0,g);}}
 printf("unmatched exits %lld (%zu kinds) ",unm,um.size());printf("n=%d K=%d k=%d: shapes %zu -> %zu (done %zu, last gen %d) configs %zu halts %lld first at gen %d from %s\n",n,K,k,s0,S.size(),w,gen.back(),q.size(),halts,hg,he.c_str());
 if(argc>6){FILE*o=fopen(v[6],"w");for(auto&x:S){fprintf(o,"%c",'A'+x.first);for(int j=0;j<n;j++)fputc('0'+(x.second>>j&1),o);fputc('\n',o);}fclose(o);}}
