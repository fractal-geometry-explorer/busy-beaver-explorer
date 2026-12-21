#include "../far/farclosure.h"
using namespace std; typedef long long ll;
FarTM parse(string m){ FarTM t; t.ns=6; for(int q=0;q<6;q++)for(int b=0;b<2;b++){ string x=m.substr(q*7+b*3,3);
  if(x[2]=='-'){t.n[q][b]=-1;t.w[q][b]=0;t.d[q][b]=1;} else {t.w[q][b]=x[0]-'0'; t.d[q][b]=x[1]=='R'?1:-1; t.n[q][b]=x[2]-'A';}} return t;}
int U[]={2,7,10,14,17,18,17,19,22,23,17,27,28,29,30,31,17,32,33,17,34,32,17,19,35,36,37,38,32,39,13,30,40,41,38,19,42,43,39,44,44,44,43,37,43};
int K[]={0,1,2,3,3,2,2,4,2,1,5,3,3,2,2,3,2,2,2,4,3,2,2,4,1,3,2,2,6,2,4,2,2,2,2,4,2,7,4,7,7,7,4,7,7};
ll push(ll a, ll t){ ll u= t<45?U[t]:6, k=t<45?K[t]:0;
  vector<vector<ll>> L={{1,u,3,4,5},{1,u,3,4,8},{9,u,11,12,13},{1,u,15,12,16},{9,u,20,12,21},{24,u,25,12,26},{9,u,11,12,13,29,6,18},{24,u,25,12,26,29,6,18}};
  auto&v=L[k]; return a<(ll)v.size()?v[a]:6; }
int main(int c,char**v){
  FarTM tm=parse(v[1]);
  map<ll,ll> id; vector<ll> raw; auto gid=[&](ll x){auto it=id.find(x); if(it!=id.end())return it->second; ll n=raw.size(); id[x]=n; raw.push_back(x); return n;};
  gid(0);
  auto delta=[&](ll r, ll b)->ll{ ll x=raw[r]; ll u=x>>3, n=u&15, vv;
     if(x&4){ vv= n==8?u:u+1; } else if(u==0) vv=0; else { ll q=push(n,u>>4); vv=q<<4; }
     ll bits=(x<<1)&7; return gid((vv<<3)|(bits+(b?1:0))); };
  ll cnt=0; auto D=[&](ll r,ll b){ ll z=delta(r,b); cnt=raw.size(); return z;};
  FarResult R=far_closure(tm,D,(ll)5e7,(ll)1e6,&cnt);
  printf("status %d events %lld dfa %zu\n",R.status,R.events,raw.size());
}
