// Do halts come as often as the lengths suggest? Random starts of three blocks; halts against the sum over fresh exposures of 1/2^floor(log2(a+1)).
// g++ -O2 -o odds odds.cpp; ./odds SEED RUNS SIZE MOVES
#include <bits/stdc++.h>
using namespace std;typedef long long ll;
struct St{ll v[4000];int n=0;ll pop(){return v[--n];}void push(ll x){v[n++]=x;}void bump(ll k){if(k<=0)return;if(!n)v[n++]=k-1;else v[n-1]+=k;}};
int main(int c,char**v){mt19937_64 g(atoi(v[1]));int T=atoi(v[2]);ll S=atof(v[3]),N=atof(v[4]);ll halts=0,odd=0,zz=0;double hz=0;map<ll,ll> res;
 // hazard: P(random a in [2^b,2^(b+1)) +1 is a power) = 2^-b, summed over fresh exposures
 for(int t=0;t<T;t++){St L,R;L.push(S+g()%S);L.push(g()%S);L.push(g()%S);bool chain=false;
  for(ll i=1;i<=N;i++){if(!L.n){halts++;break;}if(L.n==1){ll a=L.v[0];if(!chain){int b=63-__builtin_clzll(a+1);hz+=1.0/(1ll<<b);res[a&7]++;}chain=a&1;}else chain=false;
  ll a=L.pop(),q=a/2;L.bump(q);R.bump(q);
  if(a&1){L.bump(1);R.push(0);continue;}
  if(!R.n){L.bump(3);continue;}
  ll d=R.pop();
  if(d==0){if(!R.n){L.bump(6);continue;}halts++;zz++;break;}
  if(d==1){L.bump(4);R.bump(1);continue;}
  L.bump(4);L.push(d-2);R.bump(1);
  while(true){if(!R.n){R.push(0);break;}ll e=R.pop();if(e==0){R.bump(1);break;}L.push(e-1);R.bump(1);}}}
 printf("runs %d size %lld macros %lld: halts %lld (zero-zero %lld), expected from exposures %.1f; residues mod 8:",T,S,N,halts,zz,hz);for(auto&r:res)printf(" %lld",r.second);puts("");}
