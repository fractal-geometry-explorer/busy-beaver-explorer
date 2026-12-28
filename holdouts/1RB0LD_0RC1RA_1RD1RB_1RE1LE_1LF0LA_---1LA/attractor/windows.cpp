// ./windows N STEPS
// Situations (state, N cells left, N cells right) of the runs X, Z, Y, and how many of their neighbours, made by any seen N-cell
// side on the far end, are not among them.
#include <bits/stdc++.h>
#include <ext/pb_ds/assoc_container.hpp>
using namespace std; typedef unsigned long long u64; typedef long long ll; typedef unsigned __int128 u;
const char*T[6]={"1RB1RF","1RC1LC","1LD0LE","---1LE","1RF0LB","0RA1RE"};
int wr[6][2],mv[6][2],nx[6][2];
struct K{u64 l,r;bool operator==(const K&o)const{return l==o.l&&r==o.r;}};struct HH{size_t operator()(const K&k)const{u64 h=k.l*0x9E3779B97F4A7C15ull^(k.r+0x1234567)*0xC2B2AE3D27D4EB4Full;return h^(h>>31);}};
int main(int c,char**v){for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*q=T[s]+3*r;wr[s][r]=q[0]-'0';mv[s][r]=q[1]=='R'?1:-1;nx[s][r]=q[0]=='-'?-1:q[2]-'A';}
 int N=atoi(v[1]);ll S=atof(v[2]);u64 M=(1ull<<N)-1;int W=1<<20;vector<char>t(W,0);
 // config: head at p; l = cells p-1..p-N (bit0 nearest), r = cells p..p+N-1 (bit0 = head cell)
 unordered_set<K,HH> R;unordered_set<u64> LG,RG;ll mile=S/8;
 for(int st:{0,4,1}){fill(t.begin(),t.end(),0);int p=W/2,s=st;u64 l=0,r=0;for(ll i=0;i<S;i++){R.insert({l,r<<3|(u64)s});RG.insert(r);LG.insert(l);
   int x=r&1;int w=wr[s][x];t[p]=w;if(mv[s][x]>0){l=(l<<1|w)&M;p++;r=(r>>1)|((u64)t[p+N-1]<<(N-1));}else{p--;r=((r&~1ull|w)<<1|t[p])&M;l=(l>>1)|((u64)t[p-N]<<(N-1));}
   s=nx[s][x];if(st==0&&(i+1)%mile==0&&0)printf("%lld %zu\n",i+1,R.size());}
  printf("N=%d start %d: windows %zu left %zu right %zu\n",N,st,R.size(),LG.size(),RG.size());fflush(stdout);}
 // surplus: successors by the closure that are not real
 ll suc=0,out=0,hal=0;for(auto&k:R){u64 l=k.l,r=k.r>>3;int s=k.r&7;int x=r&1,w=wr[s][x];if(nx[s][x]<0)continue;for(int b=0;b<2;b++){u64 l2,r2;if(mv[s][x]>0){r2=(r>>1)|((u64)b<<(N-1));if(!RG.count(r2))continue;l2=(l<<1|w)&M;}else{l2=(l>>1)|((u64)b<<(N-1));if(!LG.count(l2))continue;r2=((r&~1ull|w)<<1|(l&1))&M;}
   suc++;if(!R.count({l2,r2<<3|(u64)nx[s][x]}))out++;}}
 printf("N=%d successors %lld, not real %lld (%.3f)\n",N,suc,out,(double)out/suc);}
