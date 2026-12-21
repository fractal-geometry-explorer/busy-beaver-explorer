// Particle model v2: same cycle map as pmc.cpp, but the walls left of the turning point (all period-2 translators)
// are kept in a deque in a moving frame, so a cycle only touches the gadget end and the turning window.
#include "pmlib.h"
#include <deque>
struct Ent{ vector<ll> f[2]; ll dL[2],dR[2],cost[2]; ll g0; }; // f[p]: form at global parity p; g0: gap before it at parity 0 (interior)
static u64 HR=0x9E3779B97F4A7C15ULL|1, HRI=0;
static u64 dbgcnt=0;
static void dbgfail(const vector<ll>&m,int why){ dbgcnt++; if(getenv("DBG") && (dbgcnt%5000)==1){ printf("fail%d:",why); for(ll x:m) printf(" %lld",x); printf("\n"); } }
struct Model2{
  vector<ll> gad;            // gadget cluster (forward order)
  ll headgap=0;              // actual gap between gadget cluster and deque front (if deque non-empty)
  deque<Ent> dq; int P=0;
  ll Csum[2]={0,0};          // sum over entries of cost[p] + interior gap costs for the transition p -> 1-p
  vector<ll> pend;           // reversed: pend.back() is the next token after the deque (or after the gadget if deque empty); starts with a gap token when non-empty
  u64 steps=0,cycles=0,flushes=0,emits=0; u64 why[6]={0}; u64 touches=0, grouped=0, touchOK=0; u64 pendLocal=0;
  bool halted=false;
  static void pushGap(vector<ll>&v,ll g){ if(g>0) push(v,-g); }
  static void push(vector<ll>&v,ll x){ if(x<0&&!v.empty()&&v.back()<0) v.back()+=x; else v.push_back(x); }
  ll gapAt(size_t i,int p){ // interior gap before entry i (i>=1) at parity p
    const Ent&e=dq[i]; if(p==0) return e.g0; return e.g0+dq[i-1].dR[0]+e.dL[0]; }
  ll interiorCost(size_t i,int p){ return 6*gapAt(i,p)+4*gapAt(i,1-p); }
  void addSums(size_t i,int sign){ for(int p=0;p<2;p++){ ll c=dq[i].cost[p]; if(i>=1) c+=interiorCost(i,p); Csum[p]+=sign*c; } }
  bool makeEnt(const vector<ll>&form,int par,Ent&e){ // form = current form at parity par
    const Res&r1=local('M','p',form); if(r1.halt||!r1.passes||r1.body.empty()||r1.body[0]<0||r1.body.back()<0) return false;
    const Res&r2=local('M','p',r1.body); if(r2.halt||!r2.passes||r2.body!=form||r1.dL+r2.dL!=-1||r1.dR+r2.dR!=1) return false;
    e.f[par]=form; e.f[1-par]=r1.body; e.dL[par]=r1.dL; e.dR[par]=r1.dR; e.dL[1-par]=r2.dL; e.dR[1-par]=r2.dR;
    for(int p=0;p<2;p++){ const Res&r = p==par? r1:r2; e.cost[p]=r.n-(6*PAD+4*(PAD+e.dL[p]))-(6*PAD+4*(PAD+e.dR[p]+1))-20; }
    return true; }
  // append entry with current-parity gap g (gap before it at the current parity P)
  bool appendEnt(const vector<ll>&form,ll g){
    Ent e; if(!makeEnt(form,P,e)) return false;
    if(dq.empty()){ e.g0=0; dq.push_back(e); headgap=g; addSums(0,1); return true; }
    const Ent&pv=dq.back();
    ll g0 = P==0 ? g : g-pv.dR[0]-e.dL[0];
    ll g1 = g0+pv.dR[0]+e.dL[0];
    if(g0<1||g1<1) return false; // would touch at some parity
    e.g0=g0; dq.push_back(e); addSums(dq.size()-1,1); return true; }
  // append a cluster whose current-parity gap to the deque tail (or headgap) is g; merges with the tail entry when they touch
  bool tryAppend(vector<ll> form,ll g){
    for(int it=0;it<8;it++){
      if(dq.empty()){ if(g==0) return false; return appendEnt(form,g); }
      if(g>=0){ Ent e; if(!makeEnt(form,P,e)) return false; const Ent&pv=dq.back(); ll g0= P==0? g : g-pv.dR[0]-e.dL[0]; ll g1=g0+pv.dR[0]+e.dL[0];
        if(g0>=1&&g1>=1){ e.g0=g0; dq.push_back(e); addSums(dq.size()-1,1); return true; }
        if(g0>=0&&g1>=0&&!(g0==0&&g1==0)){ // touch at one parity tp: accept if the merged cluster behaves as the two parts
          int tp= g0==0?0:1; ll gn= tp==0? g1:g0;
          vector<ll> mm=pv.f[tp]; mm.insert(mm.end(),e.f[tp].begin(),e.f[tp].end());
          const Res&rm=local('M','p',mm);
          vector<ll> expect=pv.f[1-tp]; expect.push_back(-gn); expect.insert(expect.end(),e.f[1-tp].begin(),e.f[1-tp].end());
          ll cA=pv.cost[tp], cB=e.cost[tp]; ll cM= rm.n-(6*PAD+4*(PAD+rm.dL))-(6*PAD+4*(PAD+rm.dR+1))-20;
          if(rm.passes&&!rm.halt&&rm.body==expect&&rm.dL==pv.dL[tp]&&rm.dR==e.dR[tp]&&cM==cA+cB+4*gn){ e.g0=g0; dq.push_back(e); addSums(dq.size()-1,1); touches++; return true; }
        } }
      // merge with the tail entry
      size_t k=dq.size()-1; vector<ll> m=dq[k].f[P]; if(g>0) m.push_back(-g); m.insert(m.end(),form.begin(),form.end());
      if(m.size()>48){ dbgfail(m,1); return false; }
      Ent e; if(!makeEnt(m,P,e)){ dbgfail(m,2); return false; }
      ll gk = k? gapAt(k,P) : headgap; addSums(k,-1); dq.pop_back();
      form=m; g=gk;
    }
    return false; }
  void popFront(){ addSums(0,-1); if(dq.size()>=2){ addSums(1,-1); ll g=gapAt(1,P); dq.pop_front(); headgap=g; dq[0].g0=0; addSums(0,1); } else dq.pop_front(); }
  // move the whole deque into pend (actual current forms); pend front gap becomes the tail gap
  void flush(){
    if(dq.empty()) return; flushes++;
    vector<ll> fw; // forward tokens: gap_head? no: deque tokens starting with first form, followed by tail is pend
    for(size_t i=0;i<dq.size();i++){ if(i) pushGap(fw,gapAt(i,P)); for(ll x:dq[i].f[P]) fw.push_back(x); }
    // pend currently starts with the tail gap (or empty = end of tape)
    // new pend (reversed) = reverse(fw) appended on top, preceded by headgap
    for(size_t i=fw.size();i-->0;) push(pend,fw[i]);
    pushGap(pend,headgap);
    dq.clear(); Csum[0]=Csum[1]=0; }
  // turning window: start with win, add the next gap+cluster until the head provably stays inside the window
  void growWindow(char left,vector<ll>&win,const Res*&r,char&right){
    while(true){
      if(pend.empty()){ right='e'; r=&local(left,'e',win); return; }
      ll gt=-pend.back(); right='f'; r=&local(left,'f',win);
      if(r->halt) return;
      if(r->passes && r->beyond < 4*min(gt,(ll)PAD)-1 && gt+r->dR>=1 && r->dR>-PAD) return;
      win.push_back(pend.back()); pend.pop_back(); while(!pend.empty()&&pend.back()>=0){ win.push_back(pend.back()); pend.pop_back(); }
    } }
  void pullTail(vector<ll>&outp,int Pn){
    size_t k=dq.size()-1; vector<ll> f=dq[k].f[Pn]; ll gg = k? (Pn==0? dq[k].g0 : dq[k].g0+dq[k-1].dR[0]+dq[k].dL[0]) : headgap;
    addSums(k,-1); dq.pop_back();
    vector<ll> tmp; pushGap(tmp,gg); for(ll x:f) tmp.push_back(x); for(ll x:outp) push(tmp,x); outp=tmp;
    if(gg==0&&!dq.empty()) pullTail(outp,Pn); }
  void processStaged(vector<pair<vector<ll>,ll>>&st,vector<ll>&outp,int Pn){
    int Ps=P; P=Pn; size_t i=0;
    while(i<st.size()){
      bool ok=false;
      for(size_t k=1;k<=6&&i+k<=st.size()&&!ok;k++){
        vector<ll> f=st[i].first; for(size_t j=1;j<k;j++){ if(st[i+j].second>0) f.push_back(-st[i+j].second); f.insert(f.end(),st[i+j].first.begin(),st[i+j].first.end()); }
        if(tryAppend(f,st[i].second)){ ok=true; i+=k; if(k>1) grouped++; }
      }
      if(!ok) break;
    }
    if(i<st.size()){ why[1]++; if(getenv("DBG2")&&why[1]%2000==1){ printf("stagefail dq=%zu i=%zu/%zu gap=%lld P=%d form:",dq.size(),i,st.size(),st[i].second,P); for(ll x:st[i].first) printf(" %lld",x); if(i+1<st.size()){ printf(" | next gap %lld:",st[i+1].second); for(ll x:st[i+1].first) printf(" %lld",x);} if(!dq.empty()){ printf(" | tail:"); for(ll x:dq.back().f[P]) printf(" %lld",x);} printf("\n"); } }
    for(;i<st.size();i++){ pushGap(outp,st[i].second); for(ll x:st[i].first) push(outp,x); }
    P=Ps; }
  bool cycle(){
    ll acc=0;
    // a. gadget
    const Res* rg=&local('G','p',gad);
    if(rg->halt){ halted=true; return false; }
    if(!rg->passes){ flush(); return turnAt(true,gad,0,0); }
    acc+=rg->n-(6*PAD+4*(PAD+rg->dR+1))-20; ll carry=rg->dR; vector<ll> newgad=rg->body;
    // b. deque
    if(!dq.empty()){
      ll ng=headgap+carry+dq[0].dL[P]; if(ng<0){ fprintf(stderr,"neg headgap\n"); exit(7);} acc+=6*headgap+4*ng; headgap=ng;
      acc+=Csum[P]; carry=dq.back().dR[P];
    }
    // c. pending, pmc-style, starting after the deque (or the gadget)
    int Pn=1-P; // parity after this cycle
    vector<ll> outp; bool canDq=true; bool turned=false; vector<pair<vector<ll>,ll>> staged;
    while(true){
      if(pend.empty()){ fprintf(stderr,"tape ended without turning\n"); exit(8);} 
      ll gap=0; bool touchTail=false; if(pend.back()<0){ gap=-pend.back(); pend.pop_back(); } else { if(dq.empty()||!staged.empty()||!outp.empty()){ fprintf(stderr,"pend gap 0 unexpected\n"); exit(8);} touchTail=true; }
      vector<ll> cl; while(!pend.empty()&&pend.back()>=0){ cl.push_back(pend.back()); pend.pop_back(); }
      bool last=pend.empty(); const Res* r; char right; pendLocal++;
      if(last){ right='e'; r=&local('M','e',cl); }
      else { r=&local('M','p',cl); right='p';
        if(!r->halt && !r->passes){
          vector<ll> win=cl; growWindow('M',win,r,right);
          cl=win;
        } }
      if(r->halt){ halted=true; return false; }
      if(touchTail){ // the deque tail and this cluster touch: check that the merged cluster behaves as the two parts
        const Ent&tl=dq.back(); vector<ll> mm=tl.f[P]; mm.insert(mm.end(),cl.begin(),cl.end());
        const Res&rm=local('M',right,mm); ll gmid=tl.dR[P]+r->dL;
        vector<ll> expect=tl.f[Pn]; pushGap(expect,gmid); for(ll x:r->body) push(expect,x);
        auto pcf=[&](const Res&q){ ll c=6*PAD+4*(PAD+q.dL); if(right=='p') c+=6*PAD+4*(PAD+q.dR+1)+20; return c; };
        ll sep=tl.cost[P]+(r->n-pcf(*r))+4*gmid, mer=rm.n-pcf(rm);
        if(gmid<0||rm.halt||rm.passes!=r->passes||rm.body!=expect||rm.dL!=tl.dL[P]||rm.dR!=r->dR||sep!=mer){ fprintf(stderr,"touch consistency failure at cycle %llu\n",cycles); exit(11);} 
        touchOK++; }
      ll pc=6*PAD+4*(PAD+r->dL); if(right=='p') pc+=6*PAD+4*(PAD+r->dR+1)+20;
      acc+=r->n-pc;
      ll ng=gap+carry+r->dL; if(ng<0){ fprintf(stderr,"negative gap c\n"); exit(5);} acc+=6*gap+4*ng;
      carry=r->dR;
      if(right=='p' && canDq && outp.empty()){ staged.push_back({r->body,ng}); continue; }
      if(canDq){ processStaged(staged,outp,Pn); canDq=false; }
      pushGap(outp,ng);
      for(ll x:r->body) push(outp,x);
      if(right!='p'){ turned=true; break; }
    }
    // put outp back on pend (front), with carry applied to the next gap
    if(!pend.empty()){ pend.back()-=carry; if(pend.back()==0) pend.pop_back(); else if(pend.back()>0){ fprintf(stderr,"neg tail\n"); exit(6);} }
    for(size_t i=outp.size();i-->0;) push(pend,outp[i]);
    // gadget: if deque empty and pend starts with a block (gap 0) -> merge into gadget; if deque non-empty and headgap==0 -> merge front
    gad=newgad;
    P=Pn;
    normalize();
    steps+=acc; cycles++; return true; }
  void normalize(){
    while(true){
      if(!dq.empty()){ if(headgap==0){ for(ll x:dq[0].f[P]) gad.push_back(x); popFront(); continue; } break; }
      if(!pend.empty()&&pend.back()>=0){ while(!pend.empty()&&pend.back()>=0){ gad.push_back(pend.back()); pend.pop_back(); } continue; }
      break; }
    // pend must start with a gap if deque non-empty and pend non-empty: if pend.back()>=0 -> pull last entry out

  }
  // the gadget cluster does not pass: pmc-style window from the gadget
  bool turnAt(bool,vector<ll>,int,int){
    vector<ll> win=gad; const Res* r; char right; growWindow('G',win,r,right);
    if(r->halt){ halted=true; return false; }
    steps+=r->n; ll carry=r->dR; emits++;
    vector<ll> body=r->body;
    if(!pend.empty()){ pend.back()-=carry; if(pend.back()==0) pend.pop_back(); }
    // body[0] is the new gadget block; the rest goes on pend
    gad.clear(); gad.push_back(body[0]);
    for(size_t i=body.size();i-->1;) push(pend,body[i]);
    P^=1; normalize(); cycles++; return true; }
  vector<ll> tokens(){ vector<ll> v=gad; for(size_t i=0;i<dq.size();i++){ ll g= i? gapAt(i,P):headgap; pushGap(v,g); for(ll x:dq[i].f[P]) push(v,x); } for(size_t i=pend.size();i-->0;) push(v,pend[i]); return v; }
  u64 hash(){ if(!HRI){ HRI=HR; for(int i=0;i<6;i++) HRI*=2-HR*HRI; } u64 h=0,pw=1; auto cell=[&](int v){ if(v) h+=pw; pw*=HR; };
    for(ll b:tokens()){ if(b<0){ for(ll j=0;j<-b;j++){cell(1);cell(1);cell(1);cell(0);} } else { for(ll j=0;j<b;j++) cell(1); cell(0);} } return h*HRI; }
};
static void rawstart2(int s0,ll S,Model2&M){
  ll N=1<<22; vector<uint8_t> t(N); ll p=N/2,lo=p; int s=s0; ll k=0;
  while(true){ int x=t[p]; if(k>=S && s==5 && t[p-1]==1){ bool ok=true; for(ll i=lo-1;i<p-1;i++) if(t[i]){ok=false;break;} if(ok) break; }
    int nx=Nx[s][x]; if(nx<0){ printf("raw halt\n"); exit(0);} t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p; k++; }
  ll hi=N; while(!t[hi-1]) hi--; vector<uint8_t> c(t.begin()+p-1,t.begin()+hi); c.push_back(0);
  ll g; vector<ll> rest; parse(c,0,c.size(),g,rest);
  M.gad={g}; M.pend.clear(); for(size_t i=rest.size();i-->0;) M.pend.push_back(rest[i]); M.steps=k; M.normalize(); }
int main(int argc,char**argv){
  int s0=atoi(argv[1]); ll S=atoll(argv[2]); double maxsteps=atof(argv[3]); ll every=atoll(argv[4]); ll hev=argc>5?atoll(argv[5]):0;
  Model2 M; rawstart2(s0,S,M);
  while((double)M.steps<maxsteps){
    if(every && M.cycles%every==0){ printf("%llu %llu dq=%zu pend=%zu memo=%zu flushes=%llu emits=%llu\n",M.steps,M.cycles,M.dq.size(),M.pend.size(),memo.size(),M.flushes,M.emits); fflush(stdout);} 
    if(hev && M.cycles%hev==0) printf("H %llu %llu %llu\n",M.cycles,M.steps,M.hash());
    if(!M.cycle()){ printf("HALT in local rule at cycle %llu steps~%llu\n",M.cycles,M.steps); return 0; }
  }
  printf("why %llu %llu %llu pendLocal %llu touches %llu grouped %llu touchOK %llu\n",M.why[0],M.why[1],M.why[2],M.pendLocal,M.touches,M.grouped,M.touchOK); printf("END steps=%llu cycles=%llu dq=%zu pend=%zu memo=%zu flushes=%llu emits=%llu\n",M.steps,M.cycles,M.dq.size(),M.pend.size(),memo.size(),M.flushes,M.emits);
}
