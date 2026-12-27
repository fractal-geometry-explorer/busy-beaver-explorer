// ./sigall STEPS K0 K1 m : union over cuts leftmost+K, K0<=K<K1, of the m-grams of signals between left extensions; prints automaton
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
int wr[6][2],mv[6][2],nx[6][2];
int main(int c,char**v){for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*q=T[s]+3*r;wr[s][r]=q[0]-'0';mv[s][r]=q[1]=='R'?1:-1;nx[s][r]=q[0]=='-'?-1:q[2]-'A';}
 ll N=atof(v[1]);int K0=atoi(v[2]),K1=atoi(v[3]),m=atoi(v[4]);int W=1<<22;vector<char>t(W,0);int p=W/2,lo=p,s=0;ll ext=0;
 int NK=K1-K0;vector<vector<int>> hist(NK);vector<int> out(NK,-1);set<vector<int>> G;vector<set<vector<int>>> GK(NK);
 for(ll i=0;i<N;i++){if(p<lo){lo=p;ext++;for(auto&h:hist)h.clear();fill(out.begin(),out.end(),-1);}
  int r=t[p];if(nx[s][r]<0){fprintf(stderr,"HALT\n");return 1;}t[p]=wr[s][r];int np=p+mv[s][r];int ns=nx[s][r];
  if(ext>30){int d=(np>p?np:p)-lo;int kk=d-K0; if(kk>=0&&kk<NK){ if(np>p)out[kk]=ns; else if(out[kk]>=0){auto&h=hist[kk];h.push_back(out[kk]*6+ns);out[kk]=-1;
     vector<int> g;int L=h.size();for(int j=max(0,L-m);j<L;j++)g.push_back(h[j]);if(L<m)g.insert(g.begin(),-1);G.insert(g);GK[kk].insert(g);}}}
  p=np;s=ns;}
 for(int k=0;k<NK;k++)fprintf(stderr,"%d:%zu ",K0+k,GK[k].size());fprintf(stderr,"\nunion %zu grams\n",G.size());
 map<vector<int>,int> id;vector<tuple<int,int,int>> E;auto gid=[&](vector<int> h){auto it=id.find(h);if(it!=id.end())return it->second;int x=id.size();id[h]=x;return x;};
 gid({-1});
 for(auto&g:G){vector<int> h(g.begin(),g.end()-1);int a=g.back();vector<int> h2(g.begin(),g.end());h2.erase(h2.begin());if(h.empty())h={-1};E.push_back({gid(h),a,gid(h2)});}
 printf("%zu\n",id.size());for(auto&[a,x,b]:E)printf("%d %d %d %d\n",a,x/6,x%6,b);}
