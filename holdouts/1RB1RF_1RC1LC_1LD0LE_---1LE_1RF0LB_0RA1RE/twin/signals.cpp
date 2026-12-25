// usage: g++ -O2 -std=c++17 -o signals signals.cpp && ./signals 40 30000
// S_d: traces (state in, state out) that a stretch of d cells with arbitrary content and a free left part can show at its right edge. DFA, minimized.
#include <bits/stdc++.h>
using namespace std;typedef string S0;
int W[6][2]={{1,1},{1,1},{1,0},{-1,1},{1,0},{0,1}},D[6][2]={{1,1},{1,-1},{-1,-1},{0,-1},{1,-1},{1,1}},N[6][2]={{1,5},{2,2},{3,4},{0,4},{5,1},{0,4}};
// dfa: tr[q][in*6+out] = next or -1 ; in/out states 0..5
typedef vector<array<int,36>> A;
A minim(const A&a,int&init){int n=a.size();vector<int> c(n,0);int k=1;while(1){map<vector<int>,int> M;vector<int> d(n);for(int i=0;i<n;i++){vector<int> v(37);v[36]=c[i];for(int j=0;j<36;j++)v[j]=a[i][j]<0?-1:c[a[i][j]];d[i]=M.emplace(v,(int)M.size()).first->second;}c=d;if((int)M.size()==k)break;k=M.size();}A r(k);for(int i=0;i<n;i++)for(int j=0;j<36;j++)r[c[i]][j]=a[i][j]<0?-1:c[a[i][j]];init=c[init];return r;}
int main(int c,char**v){int dm=atoi(v[1]);size_t cap=atol(v[2]);A a(1);int init=0;for(int j=0;j<36;j++)a[0][j]=0;
 for(int d=1;d<=dm;d++){ // nfa states: (cell, q) ; macro: in s -> set of (out, cell', q')
  int n=a.size();map<pair<int,int>,vector<pair<int,int>>> memo;auto mv=[&](int st,int s)->vector<pair<int,int>>&{auto it=memo.find({st,s});if(it!=memo.end())return it->second;vector<pair<int,int>> res;set<pair<int,int>> seen;deque<pair<int,int>> q;q.push_back({st,s});seen.insert({st,s});while(q.size()){auto [z,t]=q.front();q.pop_front();int b=z&1,p=z>>1;if(t==3&&!b)continue;int w=W[t][b],nn=N[t][b];if(D[t][b]==1){res.push_back({nn,p*2+w});continue;}for(int o=0;o<6;o++){int p2=a[p][nn*6+o];if(p2<0)continue;pair<int,int> y{p2*2+w,o};if(seen.insert(y).second)q.push_back(y);}}sort(res.begin(),res.end());res.erase(unique(res.begin(),res.end()),res.end());return memo[{st,s}]=res;};
  map<vector<int>,int> id;vector<vector<int>> L;A r;auto add=[&](const vector<int>&x){auto z=id.emplace(x,(int)L.size());if(z.second){L.push_back(x);array<int,36> e;e.fill(-1);r.push_back(e);}return z.first->second;};vector<int> all;for(int i=0;i<n;i++){all.push_back(2*i);all.push_back(2*i+1);} // any content, any inner state
  vector<int> st0={2*init,2*init+1};add(st0);bool over=false;for(size_t i=0;i<L.size();i++){if(L.size()>cap){over=true;break;}auto cur=L[i];for(int s=1;s<=4;s++){vector<int> o[6];for(int x:cur)for(auto&y:mv(x,s))o[y.first].push_back(y.second);for(int k=0;k<6;k++)if(o[k].size()){sort(o[k].begin(),o[k].end());o[k].erase(unique(o[k].begin(),o[k].end()),o[k].end());int j=add(o[k]);r[i][s*6+k]=j;}}}
  if(over){printf("d%d over cap (from %d)\n",d,n);break;}init=0;size_t raw=r.size();a=minim(r,init);int e=0;for(auto&x:a)for(int y:x)e+=y>=0;printf("d%d dfa %zu min %zu edges %d init",d,raw,a.size(),e);for(int s=1;s<=4;s++){printf(" %c:",65+s);for(int k=0;k<6;k++)if(a[init][s*6+k]>=0)printf("%c",65+k);}{ // canonical form (breadth-first numbering), to compare the automata of successive d
   static S0 last;vector<int> nu(a.size(),-1),od{init};nu[init]=0;S0 cf;for(size_t i=0;i<od.size();i++)for(int j=0;j<36;j++){int y=a[od[i]][j];if(y>=0&&nu[y]<0){nu[y]=od.size();od.push_back(y);}cf+=to_string(y<0?-1:nu[y])+",";}printf(cf==last?" same automaton as before":"");last=cf;}
  puts("");fflush(stdout);}
}
