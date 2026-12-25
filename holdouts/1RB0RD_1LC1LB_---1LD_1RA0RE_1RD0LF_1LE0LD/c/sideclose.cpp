// forward closure, exact classes: top K alternating runs capped at C (same parity) + blank flag + residues of the whole side
// usage fx C K cap  mLen mWalls mOdd mOnes mAlt(sum of (-1)^walls * len)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <unordered_map>
#include <map>
using namespace std;typedef unsigned long long u;
int C,K,M[5];const char*T="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";
// q: bytes: f, nruns, z, runs[K], res[5]
typedef string Q;map<Q,int> id;vector<Q> qs;vector<int> cn[2];vector<vector<pair<int,int>>> pops;
Q cons(int x,const Q&q){int f=q[0],n=q[1];Q r=q;string runs=q.substr(3,n);bool nw=false;
 if(n&&x!=f){int a=runs[0];runs[0]=a==C?C-1:a+1;}else{if(n&&x==f)nw=true;runs=string(1,(char)1)+runs;if((int)runs.size()>K){runs.resize(K);r[2]=0;}}
 int e=3+K;r[0]=x;r[1]=runs.size();for(int i=0;i<K;i++)r[3+i]=i<(int)runs.size()?runs[i]:0;
 auto md=[&](int i,int d){if(M[i]>1)r[e+i]=((q[e+i]+d)%M[i]+M[i])%M[i];};
 md(0,1);if(nw)md(1,1);
 // odd completed gaps: gap completed when a new wall appears; need parity of the finished (current first) run
 if(nw)md(2,q[3]&1);
 md(3,x);
 // position parity signed ones: position from head flips on each cons
 if(M[4]>1){int o=q[e+4];r[e+4]=(((x-o)%M[4])+M[4])%M[4];}
 return r;}
int main(int c,char**v){C=atoi(v[1]);K=atoi(v[2]);size_t cap=atof(v[3]);for(int i=0;i<5;i++)M[i]=i+4<c?atoi(v[i+4]):1;
 Q B(3+K+5,(char)0);B[2]=1;auto get=[&](const Q&q){auto it=id.find(q);if(it!=id.end())return it->second;int k=qs.size();id[q]=k;qs.push_back(q);return k;};
 get(B);for(size_t i=0;i<qs.size();i++){for(int x=0;x<2;x++){int k=get(cons(x,Q(qs[i])));cn[x].push_back(k);}if(qs.size()>2000000){puts("classes");return 0;}}
 pops.resize(qs.size());pops[0].push_back({0,0});for(size_t i=0;i<qs.size();i++)for(int x=0;x<2;x++)pops[cn[x][i]].push_back({x,(int)i});
 unordered_map<u,int> dep;dep.reserve(cap*1.2);vector<u> S;auto key=[&](int s,u l,u r){return (l*qs.size()+r)*6+s;};
 S.push_back(key(0,0,0));dep[S[0]]=0;u N=qs.size();
 for(size_t i=0;i<S.size();i++){u k=S[i];int s=k%6;u r=k/6%N,l=k/6/N;int d=dep[k];
  for(auto&p:pops[r]){const char*a=T+s*7+p.first*3;if(a[0]=='-'){printf("C%d K%d mod %d %d %d %d %d: HALT reached at depth %d, classes %zu, set %zu\n",C,K,M[0],M[1],M[2],M[3],M[4],d,qs.size(),S.size());return 0;}
   int w=a[0]-'0',t=a[2]-'A';if(a[1]=='R'){u n=key(t,cn[w][l],p.second);if(dep.emplace(n,d+1).second)S.push_back(n);}
   else for(auto&y:pops[l]){u n=key(t,y.second,cn[y.first][cn[w][p.second]]);if(dep.emplace(n,d+1).second)S.push_back(n);}}
  if(S.size()>cap){printf("C%d K%d mod %d %d %d %d %d: cap, depth %d, classes %zu\n",C,K,M[0],M[1],M[2],M[3],M[4],d,qs.size());return 0;}}
 printf("C%d K%d mod %d %d %d %d %d: CLOSED %zu classes %zu\n",C,K,M[0],M[1],M[2],M[3],M[4],S.size(),qs.size());}
