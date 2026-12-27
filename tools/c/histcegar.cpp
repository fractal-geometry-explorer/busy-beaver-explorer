// histcegar.cpp: closed sets with learned contexts.  A half tape is known by its nearest cells (bit + last k visits), as many as a context
// tree asks for.  The tree starts at N0 cells and grows where the closed set leaves the real run (steps WARM to WARM + LEARN).
//   g++ -O2 -march=native -o histcegar tools/c/histcegar.cpp
//   ./histcegar MACHINE WARM LEARN MAXCONF SECONDS k [N0 HALTS MODE SLACK]
// MODE 3 (the one that works; use "1 1000 3 1"): every configuration that the real run does not make but whose parent it makes deepens
// the shallower of the two contexts, the shallowest first, up to SLACK more.  MODE 0 to 2 follow only derivations of false halts.
// Prints CLOSED (never halts), limit (size or time) or stuck.  64-bit hashes: a "CLOSED" is a hint to be checked, not a proof.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <chrono>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
struct H{size_t operator()(u64 x)const{x^=x>>31;x*=0x9e3779b97f4a7c15ULL;x^=x>>29;return x;}};
template<class V> using M=unordered_map<u64,V,H>;
int slack=1,mode=0,n0=1,nh=12;int nx[6][2],wr[6][2],dr[6][2],k1; struct Sym{int b;u64 h;}; M<int> sid;vector<Sym> sy;vector<int> stepc;
int mk(int b,u64 h){u64 k=(h<<1)|b;auto it=sid.find(k);if(it!=sid.end())return it->second;int i=sy.size();sid[k]=i;sy.push_back({b,h});for(int q=0;q<6;q++)stepc.push_back(-1);return i;}
int wrt(int s,int q){int r=stepc[s*6+q];if(r>=0)return r;Sym z=sy[s];int e=2*q+z.b;u64 h=k1?((z.h<<4)|(e+1))&((1ULL<<(4*k1))-1):1;int v=mk(wr[q][z.b],h);return stepc[s*6+q]=v;}
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct Tree{M<int> ch;vector<char> ex{1};vector<int> par{-1},sm{-1},dep{0};M<int> pc;int nexp=1,maxd=1;
 int child(int n,int y){u64 k=((u64)n<<32)|(u32)y;auto it=ch.find(k);if(it!=ch.end())return it->second;int i=ex.size();ch[k]=i;ex.push_back(dep[n]+1<n0);par.push_back(n);sm.push_back(y);dep.push_back(dep[n]+1);return i;}
 vector<int> path(int n){vector<int> v;while(n>0){v.push_back(sm[n]);n=par[n];}reverse(v.begin(),v.end());return v;}
 int push(int x,int y){u64 k=((u64)x<<32)|(u32)y;auto it=pc.find(k);if(it!=pc.end())return it->second;vector<int> v=path(x);int n=child(0,y);size_t i=0;while(ex[n]){n=child(n,v[i]);i++;}pc[k]=n;return n;}
 void expand(vector<int> v){for(size_t a=0;a<=v.size();a++){int n=0;for(size_t i=a;i<v.size();i++)n=child(n,v[i]);if(!ex[n]){ex[n]=1;nexp++;maxd=max(maxd,dep[n]+1);}}pc.clear();}};
Tree T[2];struct C{int q,s,l,r,p;};
int main(int c,char**a){string m=a[1];for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*p=&m[q*7+3*b];if(p[0]=='-')nx[q][b]=-1;else{nx[q][b]=p[2]-'A';wr[q][b]=p[0]-'0';dr[q][b]=p[1]=='R';}}
 int warm=atoi(a[2]),L=atoi(a[3]),maxc=atoi(a[4]);double tl=atof(a[5]);k1=atoi(a[6]);if(c>7)n0=atoi(a[7]);if(c>8)nh=atoi(a[8]);if(c>9)mode=atoi(a[9]);if(c>10)slack=atoi(a[10]);double t0=now();mk(0,0);
 size_t W=2*(warm+L)+4;vector<int>tp(W,0);int h=W/2,lo=h,hi=h,q=0;for(int t=0;t<warm;t++){int s=tp[h],b=sy[s].b;if(nx[q][b]<0){puts("halts");return 0;}tp[h]=wrt(s,q);h+=dr[q][b]?1:-1;q=nx[q][b];lo=min(lo,h);hi=max(hi,h);}
 // real trajectory after warm: directions and cells written/read
 vector<int> tq(L+1),tr(L+1),tw(L+1);{vector<int>x=tp;int hh=h,qq=q;for(int t=0;t<=L;t++){int s=x[hh],b=sy[s].b;if(nx[qq][b]<0){puts("halts");return 0;}tq[t]=qq;tr[t]=s;x[hh]=tw[t]=wrt(s,qq);hh+=dr[qq][b]?1:-1;qq=nx[qq][b];}}
 int it=0,res=-1;size_t cn=0;
 for(;;it++){ if(now()-t0>tl){res=2;break;}
  // class of blank and start stacks
  int bl[2];for(int d=0;d<2;d++){int n=0;while(T[d].ex[n])n=T[d].child(n,0);bl[d]=n;}
  vector<vector<int>> pred[2],wait[2];M<char> es[2];vector<C> cs;M<char> sc;vector<int> halts;bool ov=false;
  M<char> real;auto key=[](int q,int s,int l,int r){return ((u64)q<<61)^((u64)s*0x9E3779B97F4A7C15ULL)^((u64)l<<30)^(u64)r;};
  vector<int> st[2];st[0]={bl[0]};st[1]={bl[1]};vector<pair<int,int>> e0[2];
  e0[0].push_back({bl[0],bl[0]});e0[1].push_back({bl[1],bl[1]});
  for(int i=lo;i<h;i++){int y=T[0].push(st[0].back(),tp[i]);e0[0].push_back({st[0].back(),y});st[0].push_back(y);}
  for(int i=hi;i>h;i--){int y=T[1].push(st[1].back(),tp[i]);e0[1].push_back({st[1].back(),y});st[1].push_back(y);}
  int sl=st[0].back(),sr=st[1].back();
  for(int t=0;t<=L;t++){int l=st[0].back(),r=st[1].back();real.emplace(key(tq[t],tr[t],l,r),1);int d=dr[tq[t]][sy[tr[t]].b];int nb=T[1-d].push(st[1-d].back(),tw[t]);st[1-d].push_back(nb);if(st[d].size()>1)st[d].pop_back();}
  auto grow=[&](int d,int i){if((int)pred[d].size()<=i){pred[d].resize(i+1000);wait[d].resize(i+1000);}};
  auto add=[&](int q,int s,int l,int r,int p){if(s>=1<<17||l>=1<<26||r>=1<<26){ov=true;return;}if(sc.emplace(key(q,s,l,r),1).second){cs.push_back({q,s,l,r,p});if(nx[q][sy[s].b]<0)halts.push_back(cs.size()-1);}};
  auto edge=[&](int d,int f,int to){if(!es[d].emplace(((u64)f<<32)|(u32)to,1).second)return;grow(d,to);pred[d][to].push_back(f);auto w=wait[d][to];int n=to;while(T[d].dep[n]>1)n=T[d].par[n];int cell=T[d].sm[n];
    for(int i:w){C c=cs[i];int b=sy[c.s].b,q=nx[c.q][b];int nb=T[1-d].push(d?c.l:c.r,wrt(c.s,c.q));if(d)add(q,cell,nb,f,i);else add(q,cell,f,nb,i);}};
  for(int d=0;d<2;d++)for(auto&x:e0[d])edge(d,x.first,x.second);
  add(tq[0],tr[0],sl,sr,-1);
  for(size_t i=0;i<cs.size()&&(int)halts.size()<nh;i++){if(ov||(int)cs.size()>maxc||((i&1023)==0&&now()-t0>tl)){ov=true;break;}
   C c=cs[i];int b=sy[c.s].b;if(nx[c.q][b]<0)continue;int w=wrt(c.s,c.q),d=dr[c.q][b],fr=d?c.r:c.l,bk=d?c.l:c.r,q=nx[c.q][b];int nb=T[1-d].push(bk,w);grow(d,fr);wait[d][fr].push_back(i);auto ps=pred[d][fr];int n=fr;while(T[d].dep[n]>1)n=T[d].par[n];int cell=T[d].sm[n];
   for(int p:ps){if(d)add(q,cell,nb,p,i);else add(q,cell,p,nb,i);}edge(1-d,bk,nb);}
  cn=cs.size(); if(halts.empty()){res=ov?2:1;break;}
  bool any=false;if(mode==3){int md=1000;vector<pair<int,int>> ex;vector<char> rl(cs.size());for(size_t i=0;i<cs.size();i++){rl[i]=real.count(key(cs[i].q,cs[i].s,cs[i].l,cs[i].r));if(!rl[i]&&cs[i].p>=0&&rl[cs[i].p]){C p=cs[cs[i].p];int d=dr[p.q][sy[p.s].b];int f=d?p.r:p.l,g=d?p.l:p.r;if(T[1-d].dep[g]<T[d].dep[f]){f=g;d=1-d;}ex.push_back({d,f});md=min(md,T[d].dep[f]);}}
   for(auto&e:ex)if(T[e.first].dep[e.second]<=md+slack&&!T[e.first].ex[e.second]){T[e.first].expand(T[e.first].path(e.second));any=true;}if(!any){res=3;break;}continue;}for(int x:halts){int u=-1;for(int i=x;i>=0;i=cs[i].p)if(!real.count(key(cs[i].q,cs[i].s,cs[i].l,cs[i].r)))u=i;if(u<0||cs[u].p<0)continue;C p=cs[cs[u].p];int d=dr[p.q][sy[p.s].b];int f=d?p.r:p.l;int f2=d?p.l:p.r;if(mode==1&&T[1-d].dep[f2]<T[d].dep[f]){f=f2;d=1-d;}if(mode==2){if(!T[1-d].ex[f2]){T[1-d].expand(T[1-d].path(f2));any=true;}}if(!T[d].ex[f]){T[d].expand(T[d].path(f));any=true;}}
  if(!any){res=3;break;}
 }
 printf("%s %s k %d warm %d iter %d confs %zu tree %d %d depth %d %d syms %zu %.0fs\n",a[1],res==1?"CLOSED":res==2?"limit":"stuck",k1,warm,it,cn,T[0].nexp,T[1].nexp,T[0].maxd,T[1].maxd,sy.size(),now()-t0);}
