// ./sigreal STEPS K m > aut : signals (state leaving over the cut at leftmost+K, state coming back) in the real run, as an automaton of m-grams (restart at each left extension)
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
int wr[6][2],mv[6][2],nx[6][2];
int main(int c,char**v){for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*q=T[s]+3*r;wr[s][r]=q[0]-'0';mv[s][r]=q[1]=='R'?1:-1;nx[s][r]=q[0]=='-'?-1:q[2]-'A';}
 ll N=atof(v[1]);int K=atoi(v[2]),m=atoi(v[3]);int W=1<<22;vector<char>t(W,0);int p=W/2,lo=p,hi=p,s=0;ll ext=0;
 set<vector<int>> G;vector<int> hist;int out=-1;ll last=0;
 for(ll i=0;i<N;i++){if(p<lo){lo=p;ext++;hist.clear();out=-1;}
  int r=t[p];if(nx[s][r]<0){fprintf(stderr,"HALT\n");return 1;}t[p]=wr[s][r];int np=p+mv[s][r];int ns=nx[s][r];
  if(ext>30){int cut=lo+K; if(p==cut-1&&np==cut)out=ns; else if(p==cut&&np==cut-1&&out>=0){hist.push_back(out*6+ns);out=-1;
     vector<int> g;int L=hist.size();for(int j=max(0,L-m);j<L;j++)g.push_back(hist[j]);if(L<m)g.insert(g.begin(),-1);if(G.insert(g).second)last=ext;}}
  p=np;s=ns;}
 // automaton: node = last up to m-1 signals (with -1 start marker if short); edges from grams
 map<vector<int>,int> id;vector<tuple<int,int,int>> E;auto gid=[&](vector<int> h){auto it=id.find(h);if(it!=id.end())return it->second;int x=id.size();id[h]=x;return x;};
 gid({-1});
 for(auto&g:G){vector<int> h(g.begin(),g.end()-1);int a=g.back();vector<int> h2(g.begin(),g.end());if((int)h2.size()>m-1)h2.erase(h2.begin());if(h2.size()==0)h2={};
   if(h.empty())h={-1};E.push_back({gid(h),a,gid(h2)});}
 fprintf(stderr,"ext %lld grams %zu nodes %zu last new at ext %lld\n",ext,G.size(),id.size(),last);
 printf("%zu\n",id.size());for(auto&[a,x,b]:E)printf("%d %d %d %d\n",a,x/6,x%6,b);}
