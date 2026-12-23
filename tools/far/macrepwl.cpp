// macrepwl: closed tape language in the style of RepWL / busycoq CTL, over a machine-specific vocabulary of words of
// different lengths (the "macro alphabet" of a draft rule table, tools/ruledraft) instead of fixed-length blocks.
//
// An abstract configuration is  L  q  R : two lists of items, the head on the nearest cell of R. An item is a literal
// cell or a run w^n of a vocabulary word, n kept exactly below T and as the class "T + (n - T) mod M, or more by a
// multiple of M" from there on. One step pops the head cell (a run in a class splits into the cases it stands for),
// applies the transition and pushes the written cell; pushed literals that spell a word are folded into a run and
// merged with a neighbouring run of the same word. Folding only ever enlarges the set of tapes described, so the
// closure is an over-approximation: if it is finite and contains no halting transition, the machine never halts.
// Zeros at the far ends are dropped.
//
// usage: macrepwl MACHINE WORDS T M MAXCONF        (WORDS comma-separated, as on the tape left to right; "-": none)
// WARM=N in the environment starts from the configuration after N steps instead of the blank tape.
// prints: NONHALT / UNKNOWN (halt reachable in the abstraction) / LIMIT. TRACE=1 prints the abstract path to the halt.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
struct TM { int ns; int w[8][2], d[8][2], n[8][2]; };
static TM parse(const string& M){ TM t; t.ns=(int)(M.size()+1)/7;
  for(int s=0;s<t.ns;s++) for(int b=0;b<2;b++){ string x=M.substr(7*s+3*b,3);
    if(x[0]=='-'||x[2]=='-'||x[2]=='Z'){ t.n[s][b]=-1; t.w[s][b]=1; t.d[s][b]=1; continue; }
    t.w[s][b]=x[0]-'0'; t.d[s][b]=(x[1]=='R')?1:-1; t.n[s][b]=x[2]-'A'; }
  return t; }
static vector<string> W; static vector<bool> allzero; static int T, Mo;
typedef pair<int,int> It;                 // (-1-bit, 1) literal; (word, count class)
typedef vector<It> Side;                  // near end at back
struct Conf { Side l, r; int q; bool operator<(const Conf& o) const { return tie(q,l,r)<tie(o.q,o.l,o.r); } };
static int inc(int c){ c++; if(c>=T+Mo) c-=Mo; return c; }
// cell k of word w as seen from the near end of side sd (0 = left, 1 = right): near cell first
static inline int wcell(int w,int sd,int k){ const string& s=W[w]; return (sd==0? s[s.size()-1-k] : s[k])-'0'; }
static void fold(Side& s,int sd){
  // literals at the near end that spell a word (longest first) become a run
  int best=-1;
  for(int i=0;i<(int)W.size();i++){ int n=W[i].size(); if((int)s.size()<n) continue; if(best>=0 && n<=(int)W[best].size()) continue;
    bool ok=true; for(int k=0;k<n&&ok;k++){ It x=s[s.size()-1-k]; if(x.first>=0 || -1-x.first!=wcell(i,sd,k)) ok=false; }
    if(ok) best=i; }
  if(best<0) return;
  int n=W[best].size(); s.resize(s.size()-n);
  if(!s.empty() && s.back().first==best){ s.back().second=inc(s.back().second); return; }
  if(s.empty() && allzero[best]) return;
  s.push_back({best,1});
}
static void push(Side& s,int sd,int bit){ if(s.empty() && bit==0) return; s.push_back({-1-bit,1}); fold(s,sd); }
// pop the near cell: every case the side stands for
static void pop(const Side& s,int sd,vector<pair<int,Side>>& out){
  if(s.empty()){ out.push_back({0,s}); return; }
  It x=s.back();
  if(x.first<0){ Side t=s; t.pop_back(); out.push_back({-1-x.first,t}); return; }
  int w=x.first, c=x.second, n=W[w].size(); vector<int> rest;           // counts left after removing one copy
  if(c<T) rest.push_back(c-1);
  else { int r=c-T; if(r>=1) rest.push_back(c-1); else { rest.push_back(T-1); rest.push_back(T+Mo-1); } }
  for(int c2:rest){ Side t=s; t.pop_back();
    if(c2>0) t.push_back({w,c2});
    for(int k=n-1;k>=1;k--){ int b=wcell(w,sd,k); if(!(t.empty()&&b==0)) t.push_back({-1-b,1}); }   // no folding: these are a proper part of w
    out.push_back({wcell(w,sd,0),t}); }
}
static string show(const Conf& c){ string o; auto it=[&](It x){ if(x.first<0) return string(1,'0'-1-x.first+0); string e=to_string(x.second); if(x.second>=T) e+="+"; return "("+W[x.first]+")^"+e; };
  for(auto& x:c.l) o+=it(x)+" "; o+="<"; o+=char('A'+c.q); o+="> "; for(int i=(int)c.r.size()-1;i>=0;i--) o+=it(c.r[i])+" "; return o; }
int main(int argc,char**argv){
  if(argc<6){ fprintf(stderr,"usage: macrepwl MACHINE WORDS T M MAXCONF\n"); return 2; }
  string M=argv[1], ws=argv[2]; T=atoi(argv[3]); Mo=max(1,atoi(argv[4])); ll maxc=atoll(argv[5]); TM tm=parse(M);
  if(ws!="-"){ stringstream ss(ws); string w; while(getline(ss,w,',')) if(!w.empty()) W.push_back(w); }
  for(auto& w:W) allzero.push_back(w.find('1')==string::npos);
  map<Conf,ll> seen; vector<const Conf*> order; vector<ll> par; deque<ll> todo; bool trace=getenv("TRACE");
  auto add=[&](const Conf& c,ll p){ auto r=seen.insert({c,(ll)order.size()}); if(r.second){ order.push_back(&r.first->first); par.push_back(p); todo.push_back(r.first->second); } };
  Conf c0; c0.q=0; ll warm=getenv("WARM")?atoll(getenv("WARM")):0;
  if(warm>0){ // warm start: the exact configuration after WARM steps, folded into items from the far ends inward
    const int C=1<<22; vector<char> tp(2*C,0); ll p=C,q=0,lo=C,hi=C;
    for(ll i=1;i<=warm;i++){ int b=tp[p]; if(tm.n[q][b]<0){ printf("HALTS %s at step %lld\n",M.c_str(),i); return 0; }
      tp[p]=tm.w[q][b]; p+=tm.d[q][b]; q=tm.n[q][b]; if(p<lo) lo=p; if(p>hi) hi=p; if(p<=1||p>=2*C-1){ fprintf(stderr,"warm run left the tape\n"); return 2; } }
    c0.q=(int)q; for(ll x=lo;x<p;x++) push(c0.l,0,tp[x]); for(ll x=hi;x>=p;x--) push(c0.r,1,tp[x]); }
  add(c0,-1); int verdict=0; ll bad=-1;
  while(!todo.empty()){
    if((ll)order.size()>maxc){ verdict=2; break; }
    ll id=todo.front(); todo.pop_front(); Conf c=*order[id];
    vector<pair<int,Side>> hs; pop(c.r,1,hs);
    for(auto& h:hs){ int b=h.first; if(tm.n[c.q][b]<0){ verdict=1; bad=id; break; }
      int w=tm.w[c.q][b], d=tm.d[c.q][b], q=tm.n[c.q][b];
      if(d>0){ Conf n; n.q=q; n.l=c.l; n.r=h.second; push(n.l,0,w); add(n,id); }
      else { Side r2=h.second; push(r2,1,w); vector<pair<int,Side>> ls; pop(c.l,0,ls);
        for(auto& l:ls){ Conf n; n.q=q; n.l=l.second; n.r=r2; push(n.r,1,l.first); add(n,id); } } }
    if(verdict) break;
  }
  if(getenv("SHOW")) for(size_t i=0;i<order.size()&&i<60;i++) fprintf(stderr,"%s\n",show(*order[i]).c_str());
  printf("%s %s words=%s T=%d M=%d warm=%lld confs=%zu\n",verdict==0?"NONHALT":verdict==1?"UNKNOWN":"LIMIT",M.c_str(),ws.c_str(),T,Mo,warm,order.size());
  if(verdict==1&&trace){ vector<ll> ch; for(ll x=bad;x>=0;x=par[x]) ch.push_back(x); reverse(ch.begin(),ch.end()); for(ll x:ch) fprintf(stderr,"  %s\n",show(*order[x]).c_str()); }
  if(verdict==0&&getenv("DUMP")){ FILE* f=fopen(getenv("DUMP"),"w"); for(auto p:order) fprintf(f,"%s\n",show(*p).c_str()); fclose(f); }
  return 0;
}
