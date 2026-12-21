#include <bits/stdc++.h>
using namespace std; typedef long long ll;
struct PH{ size_t operator()(const pair<ll,ll>&x)const{ return x.first*0x9E3779B97F4A7C15ULL ^ (x.second+7)*0xC2B2AE3D27D4EB4FULL; } };
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char buf[512];
  vector<array<ll,7>> E; unordered_map<pair<ll,ll>,int,PH> idx; ll fa=-1,fb=-1,f2a=-1,f2b=-1;
  while(fgets(buf,sizeof buf,f)){
    if(buf[0]=='F'){ sscanf(buf,"FAIL %lld %lld %lld %lld",&fa,&fb,&f2a,&f2b); continue; }
    array<ll,7> e; sscanf(buf,"%lld %lld %lld %lld %lld %lld %lld",&e[0],&e[1],&e[2],&e[3],&e[4],&e[5],&e[6]);
    idx[{(e[1]<<4)|e[0],e[2]}]=E.size(); E.push_back(e); }
  vector<char> mark(E.size(),0); deque<int> Q;
  auto add=[&](ll k1,ll k2){ auto it=idx.find({k1,k2}); if(it!=idx.end() && !mark[it->second]){ mark[it->second]=1; Q.push_back(it->second);} };
  add(fa,fb); add(f2a,f2b);
  while(!Q.empty()){ int i=Q.front(); Q.pop_front(); add(E[i][3],E[i][4]); add(E[i][5],E[i][6]); }
  FILE*g=fopen(argv[2],"w"); int n=0;
  for(size_t i=0;i<E.size();i++) if(mark[i]){ n++; auto p1=idx.count({E[i][3],E[i][4]})?idx[{E[i][3],E[i][4]}]:-1; auto p2=idx.count({E[i][5],E[i][6]})?idx[{E[i][5],E[i][6]}]:-1;
    fprintf(g,"%zu %lld %lld %lld %d %d\n",i,E[i][0],E[i][1],E[i][2],p1,p2); }
  fclose(g); printf("events %zu ancestors %d\n",E.size(),n);
}
