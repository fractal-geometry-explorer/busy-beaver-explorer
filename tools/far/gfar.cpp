// gfar: generic version of the generator in busycoq BB6 verify/SpaghettiS16FAR.v.  An epoch starts when the head
// makes a new extreme cell at the near end (the end opposite to the DFA's far end) after having been >= G cells away.
// Every cell boundary of the tape at an epoch start gets a tag:
//   far part  (within X cells of the far end): the exact far-end prefix (hash),
//   near cap  (within C cells of the near end): its exact distance from the near end,
//   bulk      (everything between): its distance from the near end modulo P,
// and during the epoch a history: the states in which the head crosses it (as in the Coq file).  Labels are
// (tag, history); edges label(i+1) --cell i--> label(i) are recorded for the epoch-start tape and whenever the
// labels or symbol of a cell next to the head change, so every configuration of the run is accepted.  Optional
// variants (V per epoch) rerun an epoch from the epoch-start tape with near-end P-blocks (cells A1..A2 from the near
// end) replaced by random blocks seen there, as the Coq file branches over low digits.  The DFA is the lazy subset
// construction, paired as in the Coq file with the exact far-end prefixes of the first T0 steps, and is checked
// with busycoq's FAR closure (farclosure.h).
// usage: gfar MACHINE EPOCHS mirror X C P [T0] [V A1 A2] [out.dfa]
#include "farclosure.h"
using namespace std;
static int RCOP=getenv("RCOP")?atoi(getenv("RCOP")):6, RLEN=getenv("RLEN")?atoi(getenv("RLEN")):12;
typedef long long ll; typedef unsigned long long ull;
FarTM TMm;
int main(int argc,char**argv){
  string M=argv[1]; ll T=atoll(argv[2]); int mir=atoi(argv[3]); int X=atoi(argv[4]); int C=atoi(argv[5]); int P=atoi(argv[6]);
  ll T0=argc>7?atoll(argv[7]):200000; int V=argc>8?atoi(argv[8]):0; int A1=argc>9?atoi(argv[9]):0; int A2=argc>10?atoi(argv[10]):0;
  string out=argc>11?argv[11]:""; int G=20;
  TMm=far_parse(M,mir);
  // labels
  map<pair<ull,ull>,int> lid; vector<pair<ull,ull>> labs;
  auto lab=[&](ull tag,ull h){ auto k=make_pair(tag,h); auto it=lid.find(k); if(it!=lid.end()) return it->second; int id=labs.size(); lid[k]=id; labs.push_back(k); return id; };
  unordered_set<ull> E[2];
  auto edge=[&](int a,int b,int c){ E[b].insert(((ull)a<<32)|(ull)c); };
  int L0=lab(0,0); edge(L0,0,L0);
  const ll W=1<<21;
  // one epoch (or the transient) on tape `tp` from head p, state q; tags from the tape at the start.
  // returns -1 halt, 0 limit, 1 epoch ended normally (p, q updated).  lo/hi are the extent of written cells.
  std::mt19937_64 rng(12345);
  ll Tused=0;
  auto runEpoch=[&](vector<unsigned char>&tp, ll&p, int&q, ll&lo, ll&hi, ll lim, bool transient)->int{
    // tags: near end = lo (head side), far end = hi
    ll a=lo-2, b=hi+2; vector<ull> tag(b-a+2,0);
    auto TG=[&](ll i)->ull&{ return tag[i-a]; };
    { // far-end prefix hash in which a block (period k <= 6) repeated three times becomes a cycle of tags
      ull h=0; vector<int> rec; bool inRep=false; int k=0, ph=0; vector<int> blk; ll clen=0;
      for(ll i=b;i>=a;i--){ ll dn=i-lo; ull hx;
        if(i<b){ int c=tp[i];
          if(inRep && c==blk[ph]){ ph=(ph+1)%k; }
          else { if(inRep){ inRep=false; h=(h*7919ULL+(ull)k*131ULL+(ull)ph+77)*1000003ULL; rec.clear(); }
            h=h*1000003ULL+c; rec.push_back(c); clen++;
            if(h!=0) for(int kk=1;kk<=6 && !inRep;kk++){ int n=rec.size(); int need=max(RCOP*kk,RLEN); if(n<need) continue; bool ok=true;
            for(int j=0;j<need-kk && ok;j++) if(rec[n-1-j]!=rec[n-1-j-kk]) ok=false;
              if(ok){ inRep=true; k=kk; ph=0; blk.assign(rec.end()-kk,rec.end()); } } } }
        hx = inRep? (h*1000003ULL+(ull)(1000+ph)) : h;
        ull t; if(transient) t=hx|(1ULL<<62); else if(clen<=X) t=hx&((1ULL<<60)-1); else if(dn<C) t=(2ULL<<60)+(ull)(dn+5); else t=(3ULL<<60)+(ull)(((dn%P)+P)%P);
        TG(i)=t; } }
    unordered_map<ll,ull> hs; auto H=[&](ll i)->ull{ auto it=hs.find(i); return it==hs.end()?0:it->second; };
    auto tagOf=[&](ll i)->ull{ if(i<a) return transient? (1ULL<<62) : (2ULL<<60)+999; if(i>b) return 0; return TG(i); };
    auto L=[&](ll i){ return lab(tagOf(i),H(i)); };
    for(ll i=a;i<=b;i++) edge(L(i+1),tp[i],L(i));
    bool armed=false; ll lo0=lo;
    for(ll s=0;s<lim;s++){
      int r=tp[p]; if(TMm.n[q][r]<0) return -1;
      tp[p]=TMm.w[q][r]; int d=TMm.d[q][r]; int q2=TMm.n[q][r];
      ll bd = d>0? p+1 : p; hs[bd]=H(bd)*1000003ULL+(ull)(q2*2+(d>0)+1);
      p+=d; q=q2;
      if(p<lo){ lo=p; if(armed){ edge(L(p+1),tp[p],L(p)); return 1; } }
      if(p>hi) hi=p;
      if(p>lo+G) armed=true;
      edge(L(p+1),tp[p],L(p)); edge(L(p+2),tp[p+1],L(p+1));
      if(p<2||p>=(ll)tp.size()-3) return 0;
    }
    return 0; };
  // ---- real run: transient, then epochs; variants after each epoch start
  vector<unsigned char> tape(W,0); ll p=W/2, lo=p, hi=p; int q=0; ll done=0; ll epochs=0;
  // pool of near blocks
  map<vector<unsigned char>,int> poolm; vector<vector<unsigned char>> pool;
  bool transient=true;
  int Y=getenv("Y")?atoi(getenv("Y")):0, KB=getenv("KB")?atoi(getenv("KB")):4, MAXA=getenv("MAXA")?atoi(getenv("MAXA")):3000;
  map<vector<unsigned char>,int> nearm; vector<vector<unsigned char>> nearPool; vector<vector<unsigned char>> seeds;
  // canonical far part (read from the far end, excluding the Y near cells): blocks repeated >=3 times are cut to
  // 4 copies, and reading stops after X cells outside repeats
  auto canon=[&](const vector<unsigned char>&tp,ll lo_,ll hi_)->vector<unsigned char>{
    vector<unsigned char> outv; vector<int> rec; bool inRep=false; int k=0, ph=0, cnt=0; vector<int> blk; ll clen=0;
    ll i=hi_; while(i>=lo_ && tp[i]==0) i--;
    for(;i>=lo_+Y;i--){ int c=tp[i];
      if(inRep && c==blk[ph]){ ph=(ph+1)%k; if(ph==0) cnt++; if(cnt<4 || (cnt==4 && ph==0)) {} continue; }
      if(inRep){ // emit the block once more so the canonical string has 4 copies, then the partial phase
        inRep=false; for(int j=0;j<ph;j++) outv.push_back(blk[j]); rec.clear(); }
      if(clen>=X && ((i-lo_)%P)==P-1) break;
      outv.push_back(c); rec.push_back(c); clen++;
      for(int kk=1;kk<=6 && !inRep;kk++){ int n=rec.size(); int need=max(RCOP*kk,RLEN); if(n<need) continue; bool ok=true;
            for(int j=0;j<need-kk && ok;j++) if(rec[n-1-j]!=rec[n-1-j-kk]) ok=false;
        if(ok){ inRep=true; k=kk; ph=0; cnt=3; blk.assign(rec.end()-kk,rec.end()); int RX=getenv("RX")?atoi(getenv("RX")):32; int extra=max(1,RX-need/kk); for(int e=0;e<extra;e++) for(int j=0;j<kk;j++) outv.push_back(blk[j]); } } }
    return outv; };
  while(epochs<T){
    vector<unsigned char> snap; ll p0=p, lo0=lo, hi0=hi; int q0=q;
    if(V>0 && !transient){ snap.assign(tape.begin()+lo-4,tape.begin()+hi+5); for(int k=A1;k+P<=A2;k+=P){ vector<unsigned char> blk(tape.begin()+lo+k,tape.begin()+lo+k+P); if(!poolm.count(blk)){ poolm[blk]=1; pool.push_back(blk);} } }
    if(!transient && Y>0){ vector<unsigned char> nb(tape.begin()+lo,tape.begin()+lo+Y); nb.push_back((unsigned char)q); if(!nearm.count(nb)){ nearm[nb]=1; nearPool.push_back(nb);} seeds.push_back(canon(tape,lo,hi)); }
    int res=runEpoch(tape,p,q,lo,hi,200000000LL,transient);
    if(res<0){ printf("%s HALTS\n",M.c_str()); return 0; }
    if(res==0) break;
    epochs++;
    if(V>0 && !transient && pool.size()>1){
      for(int v=0;v<V;v++){ vector<unsigned char> tp(W,0); copy(snap.begin(),snap.end(),tp.begin()+lo0-4);
        for(int k=A1;k+P<=A2;k+=P){ auto&blk=pool[rng()%pool.size()]; copy(blk.begin(),blk.end(),tp.begin()+lo0+k); }
        ll pp=p0, ll0=lo0, hh=hi0; int qq=q0; runEpoch(tp,pp,qq,ll0,hh,40*(hi0-lo0+10)*(hi0-lo0+10),false); }
    }
    transient=false;
  }
  // ---- explore the abstraction: synthetic tapes = canonical far part + a near part from the pool
  if(Y>0){
    set<vector<unsigned char>> seenA; deque<vector<unsigned char>> qA; for(auto&x:seeds) if(seenA.insert(x).second) qA.push_back(x);
    ll runs=0, fails=0;
    while(!qA.empty() && (int)seenA.size()<MAXA){ auto A=qA.front(); qA.pop_front();
      for(int j=0;j<(int)nearPool.size() && j<KB;j++){ int jj = j==0? 0 : (int)(rng()%nearPool.size()); auto&nb=nearPool[jj];
        vector<unsigned char> tp(W,0); ll l0=W/2; for(int c=0;c<Y;c++) tp[l0+c]=nb[c];
        ll pos=l0+Y; for(ll c=(ll)A.size()-1;c>=0;c--) tp[pos++]=A[c];
        ll pp=l0, ll0=l0, hh=pos+1; int qq=nb[Y]; ll len=hh-ll0+10;
        int r=runEpoch(tp,pp,qq,ll0,hh,60*len*len+100000,false); runs++;
        if(r!=1){ fails++; continue; }
        auto B=canon(tp,ll0,hh); if(seenA.insert(B).second) qA.push_back(B); } }
    fprintf(stderr,"abstract states %zu (queue %zu) runs %lld failed %lld near pool %zu\n",seenA.size(),qA.size(),runs,fails,nearPool.size());
  }
  fprintf(stderr,"epochs %lld labels %zu edges %zu+%zu width %lld pool %zu\n",epochs,labs.size(),E[0].size(),E[1].size(),hi-lo,pool.size());
  // prefixes of the run from blank (first T0 steps), as the Coq file
  unordered_set<ull> pre; pre.insert(0);
  { vector<unsigned char> a(W,0); vector<ull> pr(W+1,0); ll x=W/2; int qq=0; for(ll s=0;s<T0;s++){ int r=a[x]; if(TMm.n[qq][r]<0) break; a[x]=TMm.w[qq][r]; int d=TMm.d[qq][r];
      if(d<0){ pr[x]=pr[x+1]*1000003ULL+a[x]; pre.insert(pr[x]); x--; pr[x]=pr[x+1]*1000003ULL+a[x]; pre.insert(pr[x]); } else x++; qq=TMm.n[qq][r]; } }
  int NL=labs.size(); vector<vector<int>> nfa[2];
  for(int bb=0;bb<2;bb++){ nfa[bb].assign(NL,{}); for(ull e:E[bb]) nfa[bb][e>>32].push_back((int)(e&0xffffffffULL)); }
  struct VH { size_t operator()(const vector<int>&v) const { size_t h=1469598103934665603ULL; for(int x:v){ h^=x; h*=1099511628211ULL;} return h; } };
  unordered_map<vector<int>,int,VH> sid; vector<vector<int>> sets;
  auto getset=[&](vector<int> v){ sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end()); auto it=sid.find(v); if(it!=sid.end()) return it->second; int id=sets.size(); sid[v]=id; sets.push_back(v); return id; };
  auto adv=[&](const vector<int>&s,int b){ vector<int> o; for(int x:s) for(int y:nfa[b][x]) o.push_back(y); sort(o.begin(),o.end()); o.erase(unique(o.begin(),o.end()),o.end()); return o; };
  vector<int> s0={L0}; for(int i=0;i<100000;i++){ auto n=adv(s0,0); if(n==s0) break; s0=n; }
  getset(s0);
  const ull SINK=~0ULL; map<pair<int,ull>,ll> pid; vector<pair<int,ull>> pst; vector<array<ll,2>> pdt;
  auto getp=[&](int s,ull n){ auto k=make_pair(s,n); auto it=pid.find(k); if(it!=pid.end()) return it->second; ll id=pst.size(); pid[k]=id; pst.push_back(k); pdt.push_back({-1,-1}); return id; };
  getp(0,0); ll cnt=1;
  auto delta=[&](ll r,int b)->ll{ if(pdt[r][b]>=0) return pdt[r][b]; auto [s,n]=pst[r]; int s2=getset(adv(sets[s],b));
    ull n2=SINK; if(n!=SINK){ ull x=n*1000003ULL+b; if(pre.count(x)) n2=x; }
    ll y=getp(s2,n2); pdt[r][b]=y; cnt=pst.size(); return y; };
  FarResult R=far_closure(TMm,delta,300000000LL,3000000,&cnt);
  int ne=-1; for(size_t i=0;i<sets.size();i++) if(sets[i].empty()) ne=i;
  const char* stn[]={"CLOSED","FAIL-halt","FAIL-limit"};
  printf("%s %s mirror=%d X=%d C=%d P=%d T0=%lld V=%d A=%d..%d epochs=%lld labels=%d sets=%zu dfa=%zu events=%lld empty=%d\n",M.c_str(),stn[R.status],mir,X,C,P,T0,V,A1,A2,epochs,NL,sets.size(),pst.size(),R.events,ne);
  if(R.status==0 && out.size()){ FILE*f=fopen(out.c_str(),"w"); fprintf(f,"%s %d %zu\n",M.c_str(),mir,pst.size());
    for(size_t i=0;i<pst.size();i++) fprintf(f,"%lld %lld\n",pdt[i][0],pdt[i][1]); fclose(f); }
  return 0;
}
