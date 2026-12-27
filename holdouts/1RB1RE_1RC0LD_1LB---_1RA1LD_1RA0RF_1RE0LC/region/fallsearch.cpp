// fallsearch.cpp: find a tape whose left part gives one of the wanted lists of answers (see falls.py), one pair at a time from the
// right.  States are lists of answers still to be produced; the most likely list (under a model trained on random tapes) goes first.
// usage: falls.py targets LOSS N | fallsearch MAXCASES MAXLEN ORDER LENGTHWEIGHT ; prints the list and the tape found
#include <bits/stdc++.h>
using namespace std; typedef string S;
static vector<array<int,4>> T; static int ORD; static vector<array<float,2>> LP; // ctx*2+call -> -log p(resp)
static mt19937_64 rng(7);
// simulation on random word recording traces
struct Sim{ vector<char>w; vector<S> tr; struct X{};
 int call(int i,int x){ if(i==0)throw X(); int r=call2(i,x); tr[i].push_back('0'+2*x+r); return r;}
 int call2(int i,int x){ char&c=w[i-1]; if(c==0){c=1;return x;}
  int r;
  if(x==0){ r=call(i-1,0); if(r==1) return zero(i); r=call(i-1,1);} else r=call(i-1,0);
  if(r==0){c=0;return 0;} r=call(i-1,0); if(r==0){c=1;return 1;} return zero(i);}
 int zero(int i){ int r=call(i-1,0); if(r)abort(); w[i-1]=1; return 0;} };
static vector<double> cnt;
static void train(){ size_t C=1; for(int i=0;i<ORD;i++)C*=5; cnt.assign(C*4,0.3); 
  for(int it=0;it<200000;it++){ Sim s; int n=120; s.w.resize(n); s.tr.resize(n+1); for(auto&c:s.w)c=rng()&1; int m=60; bool bad=false; 
    try{ for(int k=0;k<m;k++) s.call(n,rng()%4==0);}catch(Sim::X){bad=true;}
    for(int d=20;d<=n-10;d+=5){ size_t c=0; for(char ch:s.tr[d]){int l=ch-'0'; cnt[c*4+l]++; c=(c*5+l+1)%C;} } }
  LP.resize(C*2); for(size_t c=0;c<C;c++)for(int x=0;x<2;x++){double a=cnt[c*4+2*x],b=cnt[c*4+2*x+1]; LP[c*2+x]={(float)-log(a/(a+b)),(float)-log(b/(a+b))};} }
static float score(const S&t){ size_t C=LP.size()/2,c=0; float s=0; for(char ch:t){int l=ch-'0'; s+=LP[c*2+(l>>1)][l&1]; c=(c*5+l+1)%C;} return s; }
struct F{int cell,q;S u;};
static vector<F> fr,nw;
static void z(int q,const S&u,int w){ if(w==0){int p=T[q][0]; if(p>=0)nw.push_back({1,p,u+'0'});} }
static void bb(int q,const S&u,int w){ int p=T[q][0]; if(w==1&&p>=0)nw.push_back({1,p,u+'0'}); p=T[q][1]; if(p>=0)z(p,u+'1',w); }
static void a(int q,const S&u,int y,int w){ int p=T[q][2*y]; if(w==0&&p>=0)nw.push_back({0,p,u+char('0'+2*y)}); p=T[q][2*y+1]; if(p>=0)bb(p,u+char('1'+2*y),w); }
static void pre(const S&t,int c,size_t cap,vector<S>&out){ fr.clear(); fr.push_back({c,0,""});
  for(char ch:t){int l=ch-'0',x=l>>1,w=l&1; nw.clear();
    for(auto&f:fr){ if(f.u.size()>cap)continue; if(f.cell==0){ if(w==x)nw.push_back({1,f.q,f.u}); continue; }
      if(x==0){int p=T[f.q][0]; if(p>=0)a(p,f.u+'0',1,w); p=T[f.q][1]; if(p>=0)z(p,f.u+'1',w);} else a(f.q,f.u,0,w); }
    fr.swap(nw); if(fr.empty())break; }
  for(auto&f:fr)out.push_back(f.u); }
int main(int c,char**v){ size_t lim=atol(v[1]),cap=atol(v[2]); ORD=atoi(v[3]); double wl=atof(v[4]); int per=c>5?atoi(v[5]):0; train(); int n;cin>>n;T.resize(n);for(auto&r:T)for(int&x:r)cin>>x; S t;
  unordered_map<S,pair<const S*,char>> par; typedef pair<float,const S*> H; priority_queue<H,vector<H>,greater<H>> h; vector<S> tg; while(cin>>t)tg.push_back(t);
  auto pr=[&](const S&u){return (float)(score(u)+wl*u.size());};
  auto solve=[&](){ long k=0; vector<S> o; float best=1e9;
  while(!h.empty()&&par.size()<lim){ auto [sc,p]=h.top();h.pop();k++; if(p->empty()){ S w; const S*q=p; while(par[*q].first){w+=par[*q].second;q=par[*q].first;} cout<<*q<<" "<<q->size()<<" YES "<<w<<" "<<k<<endl;return true;}
    if(sc<best){best=sc; cerr<<k<<" best "<<sc<<" len "<<p->size()<<endl;}
    for(int c=0;c<2;c++){ o.clear(); pre(*p,c,cap,o); for(auto&u:o){auto r=par.emplace(u,make_pair(p,char('0'+c))); if(r.second)h.push({pr(u),&r.first->first});} } }
  cout<<(h.empty()?"IMPOSSIBLE ":"limit ")<<k<<" "<<par.size()<<" best "<<best<<endl; return false; };
  if(per){ for(auto&t:tg){ par.clear(); h={}; auto r=par.emplace(t,make_pair((const S*)0,'x')); h.push({pr(t),&r.first->first}); solve(); } }
  else { for(auto&t:tg){auto r=par.emplace(t,make_pair((const S*)0,'x')); if(r.second)h.push({pr(t),&r.first->first});} solve(); } }
