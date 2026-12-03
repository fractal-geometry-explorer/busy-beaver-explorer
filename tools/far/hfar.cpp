// hfar: FAR certificates from crossing sequences (a generic version of the generator in busycoq BB6
// verify/SpaghettiS16FAR.v).  The run from blank tape is cut into epochs: an epoch starts when the head makes a new
// extreme cell at end E after having been at least G cells away from it.  At an epoch start every cell boundary gets
//   a = the window of the k cells right of it on the tape at that moment (the state of a k-window automaton read from
//       the blank far right end),
//   s = whether it lies right of the head,
// and during the epoch it collects h = its crossings (direction, new state) in order; the boundary right of the head
// cell starts with a marker S(q) for the state q at the epoch start.  The labels (a, s, h) seen anywhere in the run
// are the NFA states.  Unlike a learned automaton, the edges are all locally consistent ones (Hennie's crossing
// sequence argument): label(i+1) --b--> label(i) whenever the window transition is one seen at an epoch start, and
// simulating cell i from its start symbol with the two crossing sequences is consistent and leaves symbol b with the
// head left of the cell (or inside it, for the head cell, which leads to a separate end node).  So the NFA accepts
// every tape that some partial epoch with seen crossing sequences can produce from a tape made of seen windows.
// Its lazy subset construction is the DFA handed to busycoq's FAR closure (farclosure.h).
// usage: hfar MACHINE STEPS [mirror=0] [E=1] [k=4] [G=20] [out.dfa]
#include "farclosure.h"
using namespace std;
typedef long long ll; typedef unsigned long long ull;
int main(int argc,char**argv){
  string M=argv[1]; ll T=atoll(argv[2]); int mir=argc>3?atoi(argv[3]):0; int E=argc>4?atoi(argv[4]):1;
  int K=argc>5?atoi(argv[5]):4; int G=argc>6?atoi(argv[6]):20; string out=argc>7?argv[7]:"";
  FarTM tm=far_parse(M,mir); bool FULL=getenv("FULL")!=nullptr;
  // ---- crossing-history trie: id 0 = empty; event codes: crossing = q*2+dir (dir 1 = R) ; start marker = 64+q
  vector<int> tpar={-1}, tev={-1}; unordered_map<ull,int> tch;
  auto ext=[&](int h,int e){ ull k=(ull)h*128+e; auto it=tch.find(k); if(it!=tch.end()) return it->second; int id=tpar.size(); tch[k]=id; tpar.push_back(h); tev.push_back(e); return id; };
  vector<vector<int>> hseq={{}}; // materialised sequences
  auto seqOf=[&](int h)->const vector<int>&{ while((int)hseq.size()<(int)tpar.size()) hseq.push_back({});
    if(h && hseq[h].empty()){ vector<int> v; for(int x=h;x;x=tpar[x]) v.push_back(tev[x]); reverse(v.begin(),v.end()); hseq[h]=v; } return hseq[h]; };
  const ll W=1<<22; vector<unsigned char> tape(W,0); vector<int> hid(W,0); vector<ull> aw(W,0); vector<unsigned char> sb(W,1);
  ull KM=(K>=32)?~0ULL:((1ULL<<(2*K))-1); // window code: 2 bits per cell (cell value+1), nearest cell in low bits
  auto win=[&](ll i){ ull c=0; for(int j=K-1;j>=0;j--) c=(c<<2)|(ull)(tape[i+j]+1); return c&KM; };
  ull a0=0; for(int j=0;j<K;j++) a0=(a0<<2)|1;
  set<ull> wins; // unused
  map<pair<ull,int>,set<ull>> atr; // observed automaton transitions (a', c) -> a at epoch starts
  int XP=getenv("XP")?atoi(getenv("XP")):0; const ull DEEP=1ULL<<62;
  struct LH { size_t operator()(const array<ull,3>&x) const { return x[0]*0x9E3779B97F4A7C15ULL ^ x[1]*0xC2B2AE3D27D4EB4FULL ^ x[2]*0x165667B19E3779F9ULL; } };
  unordered_map<array<ull,3>,int,LH> lid; vector<array<ull,3>> labs;
  auto addLab=[&](ull a,int s,int h){ array<ull,3> k={a,(ull)s,(ull)h}; auto it=lid.find(k); if(it!=lid.end()) return it->second; int id=labs.size(); lid[k]=id; labs.push_back(k); return id; };
  ll p=W/2, lo=p, hi=p; int st=0; bool armed=false; ll epochs=0;
  ll W0=getenv("W0")?atoll(getenv("W0")):0, T0=getenv("T0")?atoll(getenv("T0")):0; ll epStart=0, tnow=0;
  // exact right-tape prefixes (read from the blank far end) seen before step T0, as in upstream's `prefixes`
  auto ext1=[&](ull x,int b)->ull{ return x*1000003ULL+(ull)b; };
  vector<ull> pre(T0?W:0,0); unordered_set<ull> preSet; preSet.insert(0);
  // epoch 0: start from blank, head in cell p state 0: marker at boundary p+1; s=1 for boundaries >= p+1
  if(XP) a0=0; // exact prefix of an all-blank far part hashes to 0
  for(ll i=0;i<W;i++){ aw[i]=a0; sb[i]= i>=p+1; }
  hid[p+1]=ext(0,64+0);
  int virgin=addLab(a0,1,0); addLab(a0,0,0);
  atr[{a0,0}].insert(a0);
  auto realLen=[&](int h){ int n=0; for(int x=h;x;x=tpar[x]) if(tev[x]<64) n++; return n; };
  auto note=[&](ll b){ if(FULL) return; addLab(aw[b],sb[b],hid[b]*1024); };
  auto closeEpoch=[&](){ if(!FULL || epStart<W0) return; for(ll i=lo-2;i<=hi+3;i++){ int n=realLen(hid[i]); if(n>1000){ fprintf(stderr,"too many crossings\n"); exit(1);} for(int j=0;j<=n;j++) addLab(aw[i],sb[i],hid[i]*1024+j); } };
  note(p); note(p+1); note(p+2);
  auto startEpoch=[&](){
    ll from=lo-2, to=hi+3;
    for(ll i=from;i<=to+1;i++){ sb[i]= i>=p+1; hid[i]=0; }
    if(!XP) for(ll i=from;i<=to+1;i++) aw[i]=win(i);
    else { ull h=0; for(ll i=to+1;i>=from;i--){ if(i<=to) h=h*1000003ULL+tape[i]; aw[i]= (to+1-i<=XP)? (h&(DEEP-1)) : (DEEP|win(i)); } }
    for(ll i=from;i<=to;i++) atr[{aw[i+1],(int)tape[i]}].insert(aw[i]);
    hid[p+1]=ext(0,64+st);
    for(ll i=from;i<=to;i++) note(i);
  };
  for(ll t=0;t<T;t++){
    int r=tape[p]; if(tm.n[st][r]<0){ printf("%s HALTS %lld\n",M.c_str(),t+1); return 0; }
    tape[p]=tm.w[st][r]; int d=tm.d[st][r]; int q=tm.n[st][r];
    ll b = d>0? p+1 : p;
    hid[b]=ext(hid[b], q*2+(d>0)); note(b);
    p+=d; st=q;
    if(t<T0){ if(d<0){ pre[p+1]=ext1(pre[p+2],tape[p+1]); preSet.insert(pre[p+1]); pre[p]=ext1(pre[p+1],tape[p]); preSet.insert(pre[p]); } }
    if(p<4||p>=W-4){ printf("%s TAPE-OVERFLOW\n",M.c_str()); return 0; }
    bool ep=false;
    if(p<lo){ lo=p; if(E==1 && armed) ep=true; }
    if(p>hi){ hi=p; if(E==0 && armed) ep=true; }
    if(E==1 && p>lo+G) armed=true; if(E==0 && p<hi-G) armed=true;
    if(ep){ armed=false; epochs++; closeEpoch(); startEpoch(); epStart=t; }
  }
  int NL=labs.size();
  fprintf(stderr,"labels %d histories %zu windows %zu epochs %lld width %lld\n",NL,tpar.size(),atr.size(),epochs,hi-lo+1);
  // ---- NFA: node 2*l = label l, node 2*l+1 = label l as the head cell's left boundary (no successors)
  unordered_map<ull,vector<int>> byA; for(int l=0;l<NL;l++) byA[labs[l][0]].push_back(l);
  map<array<int,4>,int> memo; // (c, hR, hL, init) -> result code: -1 none, else b*16 + (final: 0 left, 1+q inside)
  auto local=[&](int c,int hRj,int hLj,int init)->int{ // init: -1 head left, -2 head right, q>=0 inside
    array<int,4> key={c,hRj,hLj,init}; auto it=memo.find(key); if(it!=memo.end()) return it->second;
    int hR=hRj/1024, hL=hLj/1024;
    const vector<int>&R=seqOf(hR); const vector<int>&L=seqOf(hL);
    size_t r0=0, l0=0; if(!R.empty() && R[0]>=64) r0=1; if(!L.empty() && L[0]>=64) l0=1;
    size_t jr = FULL? r0+hRj%1024 : R.size(), jl = FULL? l0+hLj%1024 : L.size();
    size_t ir=r0, il=l0;
    int sym=c, pos=init, res=-1, snap=-1; bool ok=true;
    while(true){
      if(ir==jr && il==jl && snap<0) snap = sym*16 + (pos>=0? 1+pos : (pos==-1? 0 : 15));
      if(pos>=0){ int q=pos; if(tm.n[q][sym]<0){ break; } int w=tm.w[q][sym], d=tm.d[q][sym], q2=tm.n[q][sym];
        if(d<0){ if(il<L.size()){ if(L[il]!=q2*2+0){ ok=false; break; } il++; sym=w; pos=-1; continue; } }
        else { if(ir<R.size()){ if(R[ir]!=q2*2+1){ ok=false; break; } ir++; sym=w; pos=-2; continue; } }
        break; }
      if(pos==-1){ if(il<L.size()){ int e=L[il]; if(e>=64 || (e&1)==0){ ok=false; break; } il++; pos=e>>1; continue; } break; }
      if(ir<R.size()){ int e=R[ir]; if(e>=64 || (e&1)==1){ ok=false; break; } ir++; pos=e>>1; continue; }
      break;
    }
    if(!ok || il!=L.size() || ir!=R.size() || snap<0 || snap%16==15) res=-1; else res=snap;
    memo[key]=res; return res; };
  vector<vector<int>> nfa[2]; nfa[0].assign(2*NL,{}); nfa[1].assign(2*NL,{});
  ll nedges=0;
  for(int l1=0;l1<NL;l1++){ ull a1=labs[l1][0]; int s1=labs[l1][1], h1=labs[l1][2];
    bool startB = h1 && !seqOf(h1/1024).empty() && seqOf(h1/1024)[0]>=64;
    for(int c=0;c<2;c++){ auto at=atr.find({a1,c}); if(at==atr.end()) continue; for(ull a:at->second){
      auto it=byA.find(a); if(it==byA.end()) continue;
      for(int l:it->second){ int s=labs[l][1], h=labs[l][2];
        if(s1==1 && s==0 && !startB) continue; if(s1==0 && s==1) continue; if(s1==1 && s==1 && startB) continue;
        int init = startB ? (int)(seqOf(h1/1024)[0]-64) : (s==1 ? -1 : -2);
        int r=local(c,h1,h,init); if(r<0) continue; int bsym=r/16, fin=r%16;
        nfa[bsym][2*l1].push_back(fin==0? 2*l : 2*l+1); nedges++; } } } }
  fprintf(stderr,"nfa edges %lld\n",nedges);
  // ---- lazy subset DFA
  struct VH { size_t operator()(const vector<int>&v) const { size_t h=1469598103934665603ULL; for(int x:v){ h^=x; h*=1099511628211ULL;} return h; } };
  unordered_map<vector<int>,int,VH> sid; vector<vector<int>> sets; vector<array<ll,2>> dt;
  auto getset=[&](vector<int> v){ sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end());
    auto it=sid.find(v); if(it!=sid.end()) return it->second; int id=sets.size(); sid[v]=id; sets.push_back(v); dt.push_back({-1,-1}); return id; };
  auto adv=[&](const vector<int>&s,int b){ vector<int> o; for(int x:s) for(int y:nfa[b][x]) o.push_back(y); sort(o.begin(),o.end()); o.erase(unique(o.begin(),o.end()),o.end()); return o; };
  vector<int> s0={2*virgin}; int it=0;
  while(true){ vector<int> n=adv(s0,0); if(n==s0) break; s0=n; if(++it>100000){ printf("%s NOZEROFIX\n",M.c_str()); return 0; } }
  getset(s0);
  ll cnt=1;
  auto delta0=[&](ll r,int b)->ll{ if(dt[r][b]>=0) return dt[r][b]; int y=getset(adv(sets[r],b)); dt[r][b]=y; return y; };
  // product with the exact-prefix component (SINK = ~0)
  const ull SINK=~0ULL; map<pair<ll,ull>,ll> pid; vector<pair<ll,ull>> pst; vector<array<ll,2>> pdt;
  auto getp=[&](ll s,ull n){ auto k=make_pair(s,n); auto it=pid.find(k); if(it!=pid.end()) return it->second; ll id=pst.size(); pid[k]=id; pst.push_back(k); pdt.push_back({-1,-1}); return id; };
  getp(0,0);
  auto delta=[&](ll r,int b)->ll{ if(pdt[r][b]>=0) return pdt[r][b]; auto [s,n]=pst[r]; ll s2=delta0(s,b);
    ull n2=SINK; if(T0 && n!=SINK){ ull x=ext1(n,b); if(preSet.count(x)) n2=x; } if(!T0) n2=0; // without T0 the component is constant
    ll y=getp(s2,n2); pdt[r][b]=y; cnt=pst.size(); return y; };
  FarResult R=far_closure(tm,delta,300000000LL,2000000,&cnt);
  int ne=-1; for(size_t i=0;i<sets.size();i++) if(sets[i].empty()) ne=i;
  if(getenv("FARTRACE")){ vector<string> wit(pst.size()); vector<int> seen(pst.size(),0); deque<int> dq={0}; seen[0]=1;
    while(!dq.empty()){ int r=dq.front(); dq.pop_front(); for(int bb=0;bb<2;bb++){ ll y=pdt[r][bb]; if(y>=0 && !seen[y]){ seen[y]=1; wit[y]=string(1,'0'+bb)+wit[r]; dq.push_back(y);} } }
    for(size_t i=0;i<pst.size();i++) if(pst[i].second==SINK || pst.size()<500) fprintf(stderr,"state %zu: [%s] set=%lld |set|=%zu%s\n",i,wit[i].c_str(),pst[i].first,sets[pst[i].first].size(),pst[i].second==SINK?" abstract":""); }
  const char* stn[]={"CLOSED","FAIL-halt","FAIL-limit"};
  printf("%s %s mirror=%d E=%d k=%d G=%d steps=%lld W0=%lld T0=%lld full=%d labels=%d sets=%zu dfa=%zu events=%lld empty=%d\n",M.c_str(),stn[R.status],mir,E,K,G,T,W0,T0,(int)FULL,NL,sets.size(),pst.size(),R.events,ne);
  if(R.status==0 && out.size()){
    FILE*f=fopen(out.c_str(),"w"); fprintf(f,"%s %d %zu\n",M.c_str(),mir,pst.size());
    for(size_t i=0;i<pst.size();i++) fprintf(f,"%lld %lld\n",pdt[i][0],pdt[i][1]); fclose(f);
  }
  return 0;
}
