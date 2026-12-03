// spagport: a C++ port of the DFA generator in busycoq BB6 verify/SpaghettiS16FAR.v (commit 69c20cb), checked with
// the FAR closure of farclosure.h.  It validates farclosure.h on a large certificate and lets us switch parts of the
// generator off to see which ones matter.  Labels are exact pairs (tag, history) instead of the file's hashes.
// usage: spagport [noprefix] [nobulkedge]
#include "farclosure.h"
using namespace std;
static int RCOP=getenv("RCOP")?atoi(getenv("RCOP")):6, RLEN=getenv("RLEN")?atoi(getenv("RLEN")):12;
typedef long long ll; typedef unsigned long long ull;
FarTM TMm; // mirrored machine, as in the Coq file
static int stepq(int q,int b,int&w,int&d,int&q2){ if(TMm.n[q][b]<0) return 0; w=TMm.w[q][b]; d=TMm.d[q][b]; q2=TMm.n[q][b]; return 1; }
// positives as ull with leading 1
static vector<int> raw(ull p){ vector<int> v; while(p>1){ v.push_back(p&1); p>>=1; } return v; }
static vector<int> digits(ull p, vector<int> t){ // xO a => digits a (1100 ++ t), xI a => digits a (1110 ++ t)
  while(p>1){ vector<int> d= (p&1)? vector<int>{1,1,1,0} : vector<int>{1,1,0,0}; d.insert(d.end(),t.begin(),t.end()); t=d; p>>=1; } return t; }
static int sizeNat(ull p){ int n=0; while(p){ n++; p>>=1; } return n; }
static ull top(int n,ull p){ int k=sizeNat(p)-(n+1); while(k-->0) p>>=1; return p; }
map<pair<ull,ull>,int> vid; vector<pair<ull,ull>> verts;
int vertex(ull tag,ull hist){ auto k=make_pair(tag,hist); auto it=vid.find(k); if(it!=vid.end()) return it->second; int id=verts.size(); vid[k]=id; verts.push_back(k); return id; }
set<pair<int,int>> edges[2];
static int XC=getenv("XC")?atoi(getenv("XC")):0;
static int PC=getenv("PC")?atoi(getenv("PC")):1;
static vector<int> canonS(const vector<int>& s){ // s read from the far end; the last cell is the near end
  vector<int> outv, rec, blk; bool inRep=false; int k=0, ph=0; long clen=0; size_t i=0; while(i<s.size() && s[i]==0) i++;
  for(;i<s.size();i++){ int c=s[i];
    if(inRep && c==blk[ph]){ ph=(ph+1)%k; continue; }
    if(inRep){ inRep=false; for(int j=0;j<ph;j++) outv.push_back(blk[j]); rec.clear(); }
    if(clen>=XC && ((long)(s.size()-i))%PC==0) break;
    outv.push_back(c); rec.push_back(c); clen++;
    for(int kk=1;kk<=6 && !inRep;kk++){ int n=rec.size(); int need=max(RCOP*kk,RLEN); if(n<need) continue; bool ok=true;
      for(int j=0;j<need-kk && ok;j++) if(rec[n-1-j]!=rec[n-1-j-kk]) ok=false;
      if(ok){ inRep=true; k=kk; ph=0; blk.assign(rec.end()-kk,rec.end()); int RX=getenv("RX")?atoi(getenv("RX")):1; int extra=max(1,RX-need/kk); for(int e=0;e<extra;e++) for(int j=0;j<kk;j++) outv.push_back(blk[j]); } } }
  return outv; }
int main(int argc,char**argv){
  bool noprefix=false, nobulkedge=false; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"noprefix")) noprefix=true; if(!strcmp(argv[i],"nobulkedge")) nobulkedge=true; }
  string M="1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD"; TMm=far_parse(M,true);
  vertex(0,0); // vertex 0: blank far end, empty history
  const int Dq=3;
  auto example=[&](const vector<int>& jl0,ull p,ull u, pair<vector<int>,ull>& res)->bool{
    vector<int> w={1,0,1,1,0}; for(int i=0;i<32;i++){ w.push_back(1); w.push_back(1); w.push_back(0); }
    if(XC){ w=jl0; auto t=digits(u,raw(23351)); w.insert(w.end(),t.begin(),t.end()); }
    else {
    { vector<int> r(jl0.rbegin(),jl0.rend()); w.insert(w.end(),r.begin(),r.end()); }
    { auto t=digits(p,digits(u,raw(23351))); w.insert(w.end(),t.begin(),t.end()); } }
    ll h=511+(ll)w.size(); ll bulk=h-31, cap=h-11;
    vector<int> a(h+64,0); vector<ull> tags(h+65,0);
    if(!getenv("GTAGS")){ for(size_t i=0;i<w.size();i++){ ll x=512+i; int b=w[i]; ull tag = (x==564)? tags[562] : tags[x]*65599ULL+2000+b; a[x]=b; tags[x+1]=tag; } }
    else { // gfar tags: far-end prefix hash with repeat cycles
      ull h=0; vector<int> rec; bool inRep=false; int k=0, ph=0; vector<int> blk;
      for(size_t i=0;i<w.size();i++){ ll x=512+i; int c=w[i]; a[x]=c;
        if(inRep && c==blk[ph]){ ph=(ph+1)%k; }
        else { if(inRep){ inRep=false; h=(h*7919ULL+(ull)k*131ULL+(ull)ph+77)*1000003ULL; rec.clear(); }
          h=h*1000003ULL+c; rec.push_back(c);
          if(h!=0) for(int kk=1;kk<=6 && !inRep;kk++){ int n=rec.size(); int need=max(RCOP*kk,RLEN); if(n<need) continue; bool ok=true;
            for(int j=0;j<need-kk && ok;j++) if(rec[n-1-j]!=rec[n-1-j-kk]) ok=false;
            if(ok){ inRep=true; k=kk; ph=0; blk.assign(rec.end()-kk,rec.end()); } } }
        tags[x+1] = inRep? (h*1000003ULL+(ull)(1000+ph)) : h; } }
    auto tagf=[&](ll x)->ull{ if(x<bulk) return tags[x]; if(x<=cap) return 1+((x-bulk)&3); return 8+x-cap; };
    auto learn=[&](ll x,int b,ull h0,ull h1){ int k=vertex(tagf(x),h0); ll y=x+1; edges[b].insert({k,vertex(tagf(y),h1)});
      if(y==bulk && !nobulkedge) edges[b].insert({k,vertex(tags[y],h1)}); };
    learn(511,0,0,0); for(size_t i=0;i<w.size();i++) learn(512+i,w[i],0,0);
    vector<ull> hs(h+64,0); ll x=h; int q=Dq; a[h+2]=1;
    for(int fuel=0;fuel<100000;fuel++){
      int v,d,q2; if(!stepq(q,a[x],v,d,q2)) return false;
      a[x]=v;
      if(d<0){ // mirrored L: x+1 (east)
        ll y=x+1; ull z=hs[y]*1000003ULL+(q2+1); learn(x,v,hs[x],z); hs[y]=z; x=y; q=q2;
      } else {
        if(q2==Dq && x==h+4 && a[x]==0 && a[x+1]==1){
          // normalize a (h-31)
          vector<int> s(a.begin(),a.begin()+(h-31)+1);
          if(XC){ res={canonS(s),0}; return true; }
          size_t i0=0; while(i0<s.size() && s[i0]==0) i0++; s.erase(s.begin(),s.begin()+i0);
          if(s.size()>=5) s.erase(s.begin(),s.begin()+5); else s.clear();
          while(s.size()>=3 && s[0]==1 && s[1]==1 && s[2]==0) s.erase(s.begin(),s.begin()+3);
          reverse(s.begin(),s.end());
          // parse
          vector<int> bits; size_t k=0; while(k+3<s.size() && s[k]==0 && s[k+2]==1 && s[k+3]==1){ bits.push_back(s[k+1]); k+=4; }
          vector<int> jl(s.begin()+k,s.end());
          ull P=1; for(int bi=bits.size()-1;bi>=0;bi--) P=P*2+bits[bi]; // first token = least significant
          int width; size_t L=jl.size();
          if(L==0){ ull t7=top(7,P); width= t7==216?19: t7==218?17:15; }
          else if(L==1) width= top(3,P)==10?17:13;
          else if(L==20) width=10; else if(L==30) width=5; else if(L==31) width=7; else if(L==34) width=12; else if(L==35) width=4;
          else if(L==39) width=5; else if(L==40) width=4; else if(L==43||L==44) width=2; else width=1;
          if(getenv("WCONST")) width=atoi(getenv("WCONST"));
          res={jl,top(width,P)}; return true;
        }
        hs[x]=hs[x]*1000003ULL+(q2+1); x=x-1; q=q2;
      }
    }
    return false; };
  // explore
  typedef pair<vector<int>,ull> AS; AS st0={{},901018};
  if(XC){ vector<int> w={1,0,1,1,0}; for(int i=0;i<32;i++){ w.push_back(1); w.push_back(1); w.push_back(0); } auto t=digits(901018,{}); w.insert(w.end(),t.begin(),t.end()); st0={canonS(w),0}; }
  set<AS> seen; vector<AS> todo={st0}; int fuel=getenv("FUEL")?atoi(getenv("FUEL")):4096;
  while(fuel-- > 0 && !todo.empty()){ auto c=todo.back(); todo.pop_back(); if(seen.count(c)) continue;
    vector<ull> us; if(c==st0) for(ull u=32;u<=63;u++) us.push_back(u); else us={32,33,34,49};
    for(ull u:us){ AS r; if(example(c.first,c.second,u,r)) todo.push_back(r); }
    seen.insert(c); }
  fprintf(stderr,"abstract states %zu, vertices %zu, edges %zu+%zu, todo left %zu\n",seen.size(),verts.size(),edges[0].size(),edges[1].size(),todo.size());
  vector<vector<int>> nfa[2]; for(int b=0;b<2;b++){ nfa[b].assign(verts.size(),{}); for(auto&e:edges[b]) nfa[b][e.first].push_back(e.second); }
  // prefixes of the run from blank (mirrored machine), 155479 steps
  unordered_set<ull> pre; pre.insert(0);
  { vector<int> a(4096,0); vector<ull> pr(4097,0); ll x=2048; int q=0; for(int s=0;s<155479;s++){ int v,d,q2; if(!stepq(q,a[x],v,d,q2)) break; a[x]=v;
      if(d<0){ ull y=pr[x]*1000003ULL+v; pr[x+1]=y; pre.insert(y); x++; } else x--; q=q2; } }
  struct VH { size_t operator()(const vector<int>&v) const { size_t h=1469598103934665603ULL; for(int x:v){ h^=x; h*=1099511628211ULL;} return h; } };
  unordered_map<vector<int>,int,VH> sid; vector<vector<int>> sets;
  auto getset=[&](vector<int> v){ sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end()); auto it=sid.find(v); if(it!=sid.end()) return it->second; int id=sets.size(); sid[v]=id; sets.push_back(v); return id; };
  auto adv=[&](const vector<int>&s,int b){ vector<int> o; for(int x:s) for(int y:nfa[b][x]) o.push_back(y); sort(o.begin(),o.end()); o.erase(unique(o.begin(),o.end()),o.end()); return o; };
  vector<int> s0={0}; for(int i=0;i<1024;i++){ auto n=adv(s0,0); if(n==s0) break; s0=n; }
  getset(s0);
  const ull SINK=~0ULL; map<pair<int,ull>,ll> pid; vector<pair<int,ull>> pst; vector<array<ll,2>> pdt;
  auto getp=[&](int s,ull n){ auto k=make_pair(s,n); auto it=pid.find(k); if(it!=pid.end()) return it->second; ll id=pst.size(); pid[k]=id; pst.push_back(k); pdt.push_back({-1,-1}); return id; };
  getp(0,0); ll cnt=1;
  auto delta=[&](ll r,int b)->ll{ if(pdt[r][b]>=0) return pdt[r][b]; auto [s,n]=pst[r]; int s2=getset(adv(sets[s],b));
    ull n2=SINK; if(!noprefix && n!=SINK){ ull x=n*1000003ULL+b; if(pre.count(x)) n2=x; } if(noprefix) n2=0;
    ll y=getp(s2,n2); pdt[r][b]=y; cnt=pst.size(); return y; };
  FarResult R=far_closure(TMm,delta,300000000LL,4000000,&cnt);
  if(getenv("FARTRACE")) for(size_t i=0;i<pst.size();i++) if(pst[i].second!=SINK) fprintf(stderr,"exact %zu\n",i);
  const char* stn[]={"CLOSED","FAIL-halt","FAIL-limit"};
  printf("%s %s sets=%zu dfa=%zu events=%lld\n",M.c_str(),stn[R.status],sets.size(),pst.size(),R.events);
  return 0;
}
