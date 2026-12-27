// Search for a closed set that rules the halt out for the list rules of lean/Runs.lean.  Sets of windows: the NL nearest runs on
// the left, the NR nearest on the right, runs >= K known only mod M.  Every abstract state that the rules can reach is explored;
// "CLOSED" would mean that the machine never halts.  All sizes tried reach the halt or grow past the limit.
//   g++ -O2 -std=c++17 -o windows windows.cpp && ./windows 4 5 4 2 6e6      (NL NR K M LIMIT)
#include <bits/stdc++.h>
using namespace std; typedef uint64_t U;
struct H{size_t operator()(U x)const{x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;return x;}};
int nL,nR,K,M; U mL,mR;
unordered_map<U,uint32_t,H> GL,GR; // prefix(n-1) -> bitmask of last symbol
bool grew;
int cap(int v){return v<K?v:K+(v-K)%M;}
struct S{U l,r;int q;bool operator==(const S&o)const{return l==o.l&&r==o.r&&q==o.q;}};
struct HS{size_t operator()(const S&s)const{return H()(s.l*31+s.q)^H()(s.r*0x12345677ull+7);}};
unordered_set<S,HS> seen; vector<S> work; size_t LIM;
// window: top symbol in low 4 bits
void add(unordered_map<U,uint32_t,H>&G,U w,int n){U p=w&((1ull<<(4*(n-1)))-1);int z=w>>(4*(n-1))&15;uint32_t&b=G[p];if(!(b>>z&1)){b|=1u<<z;grew=true;}}
void pushL(U&w,int v){add(GL,w,nL);w=((w<<4)|cap(v))&mL;}
void pushR(U&w,int v){add(GR,w,nR);w=((w<<4)|cap(v))&mR;}
template<class F>void popL(U w,F f){int x=w&15;U p=w>>4;uint32_t b=GL[p];for(int z=0;b;z++,b>>=1)if(b&1)f(x,p|(U)z<<(4*(nL-1)));}
template<class F>void popR(U w,F f){int x=w&15;U p=w>>4;uint32_t b=GR[p];for(int z=0;b;z++,b>>=1)if(b&1)f(x,p|(U)z<<(4*(nR-1)));}
bool halt=false;
void out(int q,U l,U r){S s{l,r,q};if(seen.insert(s).second)work.push_back(s);}
// decrement of capped v>=1 : list of possible values
vector<int> dec(int v,int d){vector<int>o; if(v<K){o.push_back(v-d);return o;} // actual v in {v, v+M,...}
  set<int>s; for(int t=0;t<K+4;t++)s.insert(cap(v+t*M-d)); return vector<int>(s.begin(),s.end());}
void proc(S s){
 if(s.q==0) popL(s.l,[&](int n,U l){ // C
   if(n==0) popL(l,[&](int m,U l2){pushL(l2,m+2);out(1,l2,s.r);});
   else if(n==1) popL(l,[&](int m,U l2){popR(s.r,[&](int a,U r){pushR(r,a+1);pushR(r,m+1);out(0,l2,r);});});
   else for(int x:dec(n,2)){U l2=l,r=s.r;pushL(l2,x);pushR(r,1);out(0,l2,r);} });
 else if(s.q==1) popL(s.l,[&](int p,U l){popR(s.r,[&](int a,U r){
   if(a==0){U l2=l;pushL(l2,p+1);out(2,l2,r);}
   else if(p==0) popL(l,[&](int k,U l2){for(int x:dec(a,1)){U r2=r,l3=l2;pushR(r2,x);pushR(r2,k+1);out(0,l3,r2);}});
   else for(int y:dec(p,1))for(int x:dec(a,1)){U l2=l,r2=r;pushL(l2,y);pushL(l2,0);pushL(l2,0);pushR(r2,x);out(1,l2,r2);} });});
 else if(s.q==2) popL(s.l,[&](int p,U l){popR(s.r,[&](int a,U r){U l2=l;pushL(l2,p+1);
   if(a==0)out(3,l2,r); else for(int x:dec(a,1)){U r2=r,l3=l2;pushR(r2,x);out(1,l3,r2);} });});
 else popL(s.l,[&](int p,U l){popR(s.r,[&](int a,U r){
   if(a){for(int x:dec(a,1)){U l2=l;pushL(l2,p);pushL(l2,x);pushL(l2,0);out(1,l2,r);}}
   else popR(r,[&](int b,U r2){if(b){halt=true;}else{pushR(r2,p+1);out(0,l,r2);}}); });});
}
int main(int c,char**v){nL=atoi(v[1]);nR=atoi(v[2]);K=atoi(v[3]);M=atoi(v[4]);LIM=atof(v[5]);mL=nL==16?~0ull:(1ull<<4*nL)-1;mR=nR==16?~0ull:(1ull<<4*nR)-1;
 add(GL,0,nL);add(GR,0,nR);out(3,0,0);int rd=0;
 while(1){grew=false;while(!work.empty()&&!halt&&seen.size()<LIM){S s=work.back();work.pop_back();proc(s);}
  rd++; if(halt||seen.size()>=LIM)break; if(!grew)break; work.assign(seen.begin(),seen.end());}
 printf("nL%d nR%d K%d M%d: %s contexts %zu GL %zu GR %zu rounds %d\n",nL,nR,K,M,halt?"HALT reachable":seen.size()>=LIM?"too big":"*** CLOSED ***",seen.size(),GL.size(),GR.size(),rd);}
