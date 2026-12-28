#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long u64;
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
// ./afterdeep STEPS STATE
// Different first n cells at left extensions of the run started in STATE (X names): all, and after an excursion of 2n cells or more.
int main(int c,char**v){ll S=atof(v[1]);int st=v[2][0]-'A';const int W=1<<21;static signed char t[W];int p=W/2,s=st,lo=p,mx=p;int wr[12],mv[12],nx[12];for(int i=0;i<12;i++){const char*q=T[i/2]+3*(i&1);wr[i]=q[0]-'0';mv[i]=q[1]=='R'?1:-1;nx[i]=q[2]-'A';}
 vector<int> ns={16,24,32,48,64,96,128,192,256,384,512,1024};vector<unordered_map<u64,int>> all(ns.size()),aft(ns.size());ll ext=0,mile=S/16;
 for(ll i=0;i<S;i++){if(p<lo){lo=p;ext++;u64 h=s+7;int k=0;for(int j=0;j<1024;j++){h=(h*1000003)^(t[p+j]+2);h*=0x9E3779B97F4A7C15ull;h^=h>>29;if(j+1==ns[k]){all[k][h]++;if(mx-p>=2*ns[k])aft[k][h]++;k++;}}mx=p;}
  if(p>mx)mx=p;int q=2*s+t[p];t[p]=wr[q];p+=mv[q];s=nx[q];
  if(i+1==mile){printf("%lld ext %lld\n",mile,ext);for(size_t k=0;k<ns.size();k++){ll a=0;for(auto&x:aft[k])a+=x.second;printf("  n=%d distinct %zu; after deep (>=2n): %zu of %lld\n",ns[k],all[k].size(),aft[k].size(),a);}mile*=4;}}}
