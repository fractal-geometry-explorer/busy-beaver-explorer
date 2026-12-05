// Cycle-level particle model of 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE (and its twins via start state).
// Tape at a sweep start: gadget block, then blocks 1^k0 (k>=0); runs of k=3 coded as negative counts.
// One cycle = local updates of clusters (non-background blocks between background runs), each computed once by
// running the real machine on the cluster with padding (memoized). Validated against the machine (see README).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <unordered_map>
#include <algorithm>
using namespace std;
typedef long long ll; typedef unsigned long long u64;
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
const int PAD=2;
struct Res{ bool passes; vector<ll> body; ll dL,dR,n; bool halt; ll beyond=0; ll n000=0; };
static ll g_n000=0;
static unordered_map<string,Res> memo;
static vector<uint8_t> tocells(ll g,const vector<ll>&rest){ vector<uint8_t> c; for(ll i=0;i<g;i++)c.push_back(1); c.push_back(0);
  for(ll b:rest){ if(b<0){ for(ll j=0;j<-b;j++){c.push_back(1);c.push_back(1);c.push_back(1);c.push_back(0);} } else { for(ll i=0;i<b;i++)c.push_back(1); c.push_back(0);} } return c; }
static void parse(const vector<uint8_t>&c,size_t a,size_t b,ll&g,vector<ll>&out){ out.clear(); ll k=0; bool first=true;
  for(size_t i=a;i<b;i++){ if(c[i]){k++;continue;} if(first){g=k;first=false;} else if(k==3){ if(!out.empty()&&out.back()<0) out.back()--; else out.push_back(-1);} else out.push_back(k); k=0; }
  if(k){ fprintf(stderr,"trailing ones\n"); exit(2);} }
// run one cycle on cells (sweep start: F on cell 1). returns false on halt
static bool runcycle(const vector<uint8_t>&cells, vector<uint8_t>&out, ll&n, ll&maxp){
  const int OFF=64; vector<uint8_t> t(OFF); t.insert(t.end(),cells.begin(),cells.end()); t.resize(t.size()+64,0);
  ll p=OFF+1; int s=5; n=0; maxp=p; ll lo=p; ll off=OFF;
  g_n000=0; int ps1=-1,px1=-1,ps2=-1,px2=-1;
  while(true){ int x=t[p]; int nx=Nx[s][x];
    if(s==0&&x==0&&ps1==2&&px1==0&&ps2==5&&px2==0){ bool inside=false; for(size_t i=p+1;i<t.size();i++) if(t[i]){inside=true;break;} if(inside) g_n000++; }
    ps2=ps1; px2=px1; ps1=s; px1=x;
    if(nx<0) return false; t[p]=W[s][x]; p+=Mv[s][x]; s=nx; n++; if(p>maxp)maxp=p; if(p<lo)lo=p;
    if(p+3>=(ll)t.size()) t.resize(t.size()+64,0);
    if(p<3){ t.insert(t.begin(),64,0); p+=64; off+=64; lo+=64; maxp+=64; }
    if(s==5 && t[p-1]==1){ bool ok=true; for(ll i=lo-1;i<p-1;i++) if(t[i]){ok=false;break;} if(ok) break; }
    if(n>100000000){ fprintf(stderr,"local run too long\n"); exit(3);} }
  ll hi=t.size(); while(hi>0&&!t[hi-1]) hi--; out.assign(t.begin()+(p-1),t.begin()+hi); out.push_back(0); maxp-=off; return true; }
static const Res& local(char left,char right,const vector<ll>&cl){
  string key; key+=left; key+=right; key.append((const char*)cl.data(),cl.size()*sizeof(ll));
  auto it=memo.find(key); if(it!=memo.end()) return it->second;
  static Res ring[8]; static int ri=0; bool big=cl.size()>40; Res& slot=ring[ri=(ri+1)&7];
#define STORE(x) (big ? (slot=(x)) : (memo[key]=(x)))
  ll g; vector<ll> rest;
  if(left=='G'){ g=cl[0]; rest.assign(cl.begin()+1,cl.end()); } else { g=4; rest.push_back(-PAD); rest.insert(rest.end(),cl.begin(),cl.end()); }
  if(right=='p'){ rest.push_back(-PAD); rest.push_back(2); rest.push_back(-PAD);} else if(right=='f') rest.push_back(-PAD);
  vector<uint8_t> c=tocells(g,rest); ll fake=(ll)c.size()-(4*PAD+3);
  vector<uint8_t> out; ll n,maxp; Res r; r.halt=false; r.dL=r.dR=0;
  if(!runcycle(c,out,n,maxp)){ r.halt=true; r.passes=false; r.n=n; return STORE(r); }
  r.n000=g_n000;
  r.n=n;
  if(right=='p' && maxp<fake){ r.passes=false; return STORE(r); }
  r.passes=true; ll g2; vector<ll> r2; parse(out,0,out.size(),g2,r2);
  vector<ll> body;
  if(left=='M'){ if(!(g2==4&&!r2.empty()&&r2[0]<0)){ fprintf(stderr,"bad M decode\n"); exit(4);} r.dL=-r2[0]-PAD; body.assign(r2.begin()+1,r2.end()); }
  else { body.push_back(g2); body.insert(body.end(),r2.begin(),r2.end()); }
  if(right=='p'){ size_t m=body.size(); if(!(m>=3&&body[m-1]==-1&&body[m-2]==2&&body[m-3]<0)){ r.passes=false; r.body.clear(); return STORE(r); }
    if(false){ fprintf(stderr,"bad pad decode %c:",left); for(ll x:cl) fprintf(stderr," %lld",x); fprintf(stderr," ->"); for(ll x:body) fprintf(stderr," %lld",x); fprintf(stderr,"\n"); exit(4);} r.dR=-body[m-3]-PAD-1; body.resize(m-3); }
  else if(right=='f'){ r.beyond=maxp-((ll)c.size()-4*PAD); if(r.beyond >= 4*PAD-1){ r.passes=false; r.body.clear(); return STORE(r); } // left the window
    if(!body.empty()&&body.back()<0){ r.dR=-body.back()-PAD; body.pop_back(); } else r.dR=-PAD; }
  r.body=body; return STORE(r); }

