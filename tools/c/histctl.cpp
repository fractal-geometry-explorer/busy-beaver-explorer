// histctl.cpp: n-gram closed sets (the decider of ngramcps.c) where every cell also carries a small automaton that reads its
// visits, with a warm start.  A cell is (bit, its last k visits as (state, bit read) pairs, a visit counter mod m0, a second one
// mod m1); ev0 and ev1 are masks of the visits that count (bit 2q+b: state q reading b).  The machine with these cells is run for WARM steps
// from blank tape, and the closure starts from that tape with all its n-windows recorded.
//   g++ -O2 -march=native -o histctl tools/c/histctl.cpp
//   ./histctl MACHINE WARM MAXCONF SECONDS                       all built-in settings (7 k x 27 counters x 5 widths)
//   ./histctl MACHINE WARM MAXCONF SECONDS k n m0 ev0 m1 ev1     one setting: r=1 closed (never halts), 0 a halt is reached, 2 limit
// Windows and cell histories are identified by 64-bit hashes: a "closed" is a hint to be checked, not a proof.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <unordered_map>
#include <map>
#include <array>
#include <chrono>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
struct H{size_t operator()(u64 x)const{x^=x>>31;x*=0x9e3779b97f4a7c15ULL;x^=x>>29;return x;}};
int nx[6][2],wr[6][2],dr[6][2];
struct Aut{int m; u32 ev;};           // count visits whose event bit (2q+s) is in ev, mod m
struct Sym{int b; u64 h; int c; };     // h: last k1 events, 4 bits each (+1), newest low
int k1; Aut A[2]; int na;
unordered_map<u64,int,H> sid; vector<Sym> sy; vector<int> stepc; // stepc[sym*6+q] -> written sym
int mk(int b,u64 h,int c){u64 k=(h<<8)|(c<<1)|b;auto it=sid.find(k);if(it!=sid.end())return it->second;int i=sy.size();sid[k]=i;sy.push_back({b,h,c});for(int q=0;q<6;q++)stepc.push_back(-1);return i;}
int wrt(int s,int q){int &r=stepc[s*6+q];if(r>=0)return r;Sym z=sy[s];int e=2*q+z.b;u64 h=z.h;if(k1){h=((h<<4)|(e+1))&(k1>=16?~0ULL:((1ULL<<(4*k1))-1));}
 int c0=z.c%A[0].m,c1=z.c/A[0].m; if(A[0].ev>>e&1)c0=(c0+1)%A[0].m; if(A[1].ev>>e&1)c1=(c1+1)%A[1].m; int v=mk(wr[q][z.b],h,c0+A[0].m*c1);stepc[s*6+q]=v;return v;}
// windows as interned (first symbol, rest window) of n symbols nearest first
struct Side{int n; unordered_map<u64,int,H> id; vector<vector<int>> w; // full n-windows
 unordered_map<u64,int,H> pid; vector<vector<int>> pw; /* n-1 prefixes */ vector<vector<int>> comp; // completions for prefix (window ids)
 vector<vector<pair<int,int>>> wait; vector<int> tail; vector<char> seen;
 u64 hv(const vector<int>&v,size_t a,size_t b){u64 x=1469598103934665603ULL;for(size_t i=a;i<b;i++){x^=v[i]+1;x*=0x100000001b3ULL;x^=x>>29;}return x;}
 int win(const vector<int>&v){u64 k=hv(v,0,v.size());auto it=id.find(k);if(it!=id.end())return it->second;int i=w.size();id[k]=i;w.push_back(v);tail.push_back(-1);seen.push_back(0);return i;}
 int pre(const vector<int>&v,int a){vector<int> p(v.begin()+a,v.begin()+a+n-1);u64 k=hv(p,0,p.size());auto it=pid.find(k);if(it!=pid.end())return it->second;int i=pw.size();pid[k]=i;pw.push_back(p);comp.push_back({});wait.push_back({});return i;}
};
struct C{int q,s,l,r;};
int run(int n,const char*tape,int len,int head,int q0,const vector<int>&tsym,int maxc,double tl){
 // returns 1 closed 0 halt 2 limit
 auto t0=chrono::steady_clock::now(); Side S[2];S[0].n=S[1].n=n; vector<C> cs; unordered_map<u64,char,H> seenc; bool ov=false;
 auto add=[&](int q,int s,int l,int r){u64 k=((u64)q<<61)^((u64)s<<44)^((u64)l<<22)^r; if(s>=1<<17||l>=1<<22||r>=1<<22){ov=true;return;} if(seenc.emplace(k,1).second)cs.push_back({q,s,l,r});};
 auto at=[&](int i){return i<0||i>=len?0:tsym[i];};
 auto rec=[&](Side&X,int wi,int d){ if(X.seen[wi])return;X.seen[wi]=1;int p=X.pre(X.w[wi],0);X.comp[p].push_back(wi);auto ws=X.wait[p];
   for(auto&cc:ws){C c=cs[cc.first]; /* complete */ int ns=0;(void)ns; int other=cc.second; int s=X.w[0].size()?0:0;(void)s; int cell=X.w[d==1?c.r:c.l][0]; int q=nx[c.q][sy[c.s].b]; if(d==1)add(q,cell,other,wi);else add(q,cell,wi,other);} };
 vector<int> v(n);
 for(int d=0;d<2;d++){for(int i=-n-1;i<=len+n;i++){ if(d==0?i>=head:i<=head)continue; for(int j=0;j<n;j++)v[j]=at(d==0?i-j:i+j); rec(S[d],S[d].win(v),d);}}
 for(int j=0;j<n;j++)v[j]=at(head-1-j);int l=S[0].win(v);for(int j=0;j<n;j++)v[j]=at(head+1+j);int r=S[1].win(v);add(q0,at(head),l,r);
 for(size_t i=0;i<cs.size();i++){ if(ov||(int)cs.size()>maxc)return 2; if((i&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tl)return 2;
  C c=cs[i];int b=sy[c.s].b;if(nx[c.q][b]<0)return 0;int w=wrt(c.s,c.q);int d=dr[c.q][b];Side&F=S[d],&B=S[1-d];int from=d==1?c.r:c.l,back=d==1?c.l:c.r;
  rec(B,back,1-d); // old back window is seen
  vector<int> nb(n);nb[0]=w;for(int j=1;j<n;j++)nb[j]=B.w[back][j-1];int nbi=B.win(nb);
  if(F.tail[from]<0){int p=F.pre(F.w[from],1);F.tail[from]=p;} int p=F.tail[from];int cell=F.w[from][0];int q=nx[c.q][b];
  F.wait[p].push_back({(int)i,nbi}); auto cp=F.comp[p]; for(int wi:cp){ if(d==1)add(q,cell,nbi,wi);else add(q,cell,wi,nbi);} 
 }
 return 1;}
int main(int c,char**a){ // hd MACHINE warm maxconf tl [k n m0 ev0 m1 ev1]
 string m=a[1];for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=&m[q*7+3*b];if(p[0]=='-'||p[2]=='H'||p[2]=='Z'||p[2]=='-')nx[q][b]=-1;else{nx[q][b]=p[2]-'A';wr[q][b]=p[0]-'0';dr[q][b]=p[1]=='R';}}
 int warm=atoi(a[2]),maxc=atoi(a[3]);double tl=atof(a[4]);
 vector<array<u32,4>> auts(1,array<u32,4>{1,0,1,0}); for(u32 x:{2,3,4,5,6,8})auts.push_back({x,0xfff,1,0});
 for(int q=0;q<6;q++)auts.push_back({2,3u<<(2*q),1,0}); for(int e=0;e<12;e++)auts.push_back({2,1u<<e,1,0}); auts.push_back({2,0x555,2,0xaaa}); auts.push_back({2,0x555,1,0});
 vector<int> ks={0,1,2,3,4,6,10},ns={1,2,3,4,6}; if(c>5){ks={atoi(a[5])};ns={atoi(a[6])};auts={{(u32)atoi(a[7]),(u32)strtol(a[8],0,0),(u32)atoi(a[9]),(u32)strtol(a[10],0,0)}};}
 int nh=0,nl=0; for(int k:ks)for(auto&u:auts){k1=k;A[0]={(int)u[0],u[1]};A[1]={(int)u[2],u[3]};sid.clear();sy.clear();stepc.clear();mk(0,0,0);
   int W=2*warm+4;vector<int> T(W>4000000?4000000:W,0);int h=T.size()/2,q=0,lo=h,hi=h;bool dead=false;for(int t=0;t<warm;t++){int s=T[h];int b=sy[s].b;if(nx[q][b]<0){dead=true;break;}T[h]=wrt(s,q);h+=dr[q][b]?1:-1;q=nx[q][b];if(h<lo)lo=h;if(h>hi)hi=h;}
   if(dead){printf("%s halts in warmup\n",a[1]);return 0;}
   vector<int> ts(T.begin()+lo,T.begin()+hi+1); 
   for(int n:ns){int r=run(n,0,ts.size(),h-lo,q,ts,maxc,tl); if(r==0)nh++;else if(r==2)nl++; if(c>5)printf("r=%d syms %zu\n",r,sy.size()); if(r==1){printf("%s CLOSED warm %d k %d n %d aut %u %x %u %x syms %zu\n",a[1],warm,k,n,u[0],u[1],u[2],u[3],sy.size());fflush(stdout);if(c<=5)return 0;} if(r==2)break;}}
 printf("%s none halt %d limit %d\n",a[1],nh,nl);}
