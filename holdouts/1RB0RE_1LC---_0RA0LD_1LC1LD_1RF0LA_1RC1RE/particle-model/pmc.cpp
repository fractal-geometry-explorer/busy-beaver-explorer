// Particle model v2: same cycle map as pmc.cpp, but the walls left of the turning point (all period-2 translators)
// are kept in a deque in a moving frame, so a cycle only touches the gadget end and the turning window.
#include "pmlib3.h"
#include <ctime>
#include <cmath>
#include <sys/stat.h>
#include <map>
#include <deque>
struct Ent{ vector<ll> f[2]; ll dL[2],dR[2],cost[2]; ll g0; }; // f[p]: form at global parity p; g0: gap before it at parity 0 (interior)
static u64 HR=0x9E3779B97F4A7C15ULL|1, HRI=0;
static u64 dbgcnt=0;
static void dbgfail(const vector<ll>&m,int why){ dbgcnt++; if(getenv("DBG") && (dbgcnt%5000)==1){ printf("fail%d:",why); for(ll x:m) printf(" %lld",x); printf("\n"); } }
static size_t FZMIN=4096;
struct Model2{
  vector<ll> gad;            // gadget cluster (forward order)
  ll headgap=0;              // actual gap between gadget cluster and deque front (if deque non-empty)
  deque<Ent> dq; int P=0;
  ll Csum[2]={0,0};          // sum over entries of cost[p] + interior gap costs for the transition p -> 1-p
  vector<ll> pend;           // reversed: pend.back() is the next token after the deque (or after the gadget if deque empty); starts with a gap token when non-empty
  u64 steps=0,cycles=0,flushes=0,emits=0; u64 n000=0; u64 why[6]={0}; u64 touches=0, grouped=0, touchOK=0; u64 pendLocal=0;
  bool halted=false;
  // Frozen rows: a large deque flushed at an emission is kept whole (with the label parity of its current forms) and
  // stands in pend as one sentinel token SENT+i. It is expanded to tokens wherever the code needs tokens, and adopted
  // whole as the new deque when the head passes it again (fast path in cycle()).
  struct Fz{ deque<Ent> d; ll Cs[2]; int Pf; bool used; };
  vector<Fz> fz; u64 adopts=0, mats=0, peels=0;
  static constexpr ll SENT=1LL<<60;
  static bool isS(ll x){ return x>=SENT; }
  static ll gapAtD(const deque<Ent>&d,size_t i,int p){ const Ent&e=d[i]; if(p==0) return e.g0; return e.g0+d[i-1].dR[0]+e.dL[0]; }
  static void fzTokens(const Fz&F,vector<ll>&fw){ for(size_t i=0;i<F.d.size();i++){ if(i){ ll g=gapAtD(F.d,i,F.Pf); if(g>0) push(fw,-g);} for(ll x:F.d[i].f[F.Pf]) fw.push_back(x);} }
  // take the first entry of the frozen row at pend[pos] out as tokens (in front of the sentinel)
  void peelAt(size_t pos){ ll id=pend[pos]-SENT; Fz&F=fz[id]; deque<Ent>&d=F.d;
    vector<ll> tok; ll g1=0;
    while(true){
      if(d.size()<2){ // put the peeled tokens back is not needed: expand the rest and the peeled part together
        vector<ll> above(pend.begin()+pos+1,pend.end()); pend.resize(pos+1); for(size_t i=tok.size();i-->0;) pend.push_back(tok[i]); for(ll x:above) push(pend,x);
        materializeAt(pos,8); return; }
      g1=gapAtD(d,1,F.Pf);
      for(int p=0;p<2;p++){ F.Cs[p]-=d[0].cost[p]; F.Cs[p]-=d[1].cost[p]+6*gapAtD(d,1,p)+4*gapAtD(d,1,1-p); F.Cs[p]+=d[1].cost[p]; }
      for(ll x:d[0].f[F.Pf]) tok.push_back(x); d.pop_front(); d[0].g0=0; peels++;
      if(g1>=1) break;
      if(g1<0){ fprintf(stderr,"peel: gap %lld\n",g1); exit(12);} }
    vector<ll> above(pend.begin()+pos+1,pend.end()); pend.resize(pos+1);
    pend.push_back(-g1);
    for(size_t i=tok.size();i-->0;) pend.push_back(tok[i]);
    for(ll x:above) push(pend,x); }
  // replace the sentinel at pend[pos] by its tokens
  void materializeAt(size_t pos,int why=0){ if(getenv("FZDBG")){ fprintf(stderr,"MAT why=%d pos=%zu n=%zu top:",why,pos,pend.size()); for(size_t q=pend.size();q-->0&&q+6>pend.size();) fprintf(stderr," %lld",isS(pend[q])?-999999:pend[q]); fprintf(stderr," cyc=%llu\n",cycles);}  ll id=pend[pos]-SENT; Fz&F=fz[id]; vector<ll> fw; fzTokens(F,fw);
    vector<ll> above(pend.begin()+pos+1,pend.end()); pend.resize(pos);
    for(size_t i=fw.size();i-->0;) push(pend,fw[i]);
    for(ll x:above) push(pend,x);
    F.d.clear(); F.d.shrink_to_fit(); F.used=false; mats++; }
  // make sure the next gap+cluster on pend (and the token after it) contain no sentinel unless it is a lone cluster
  // preceded by a gap >=1 and followed by a gap (fast-path shape); with strict=true, expand any sentinel there.
  void guardTop(bool strict){
    while(true){ size_t n=pend.size(); if(!n) return; size_t i=n; bool done=true;
      // scan: optional gap, then cluster tokens, then the next token
      size_t j=n-1; bool hadGap=false; if(pend[j]<0){ hadGap=true; if(j==0) return; j--; }
      size_t cs=j; // cluster tokens from cs down
      size_t k=cs; while(true){ if(isS(pend[k])){
          bool lone = (k==cs) && hadGap && (k==0 || pend[k-1]<0 ? false : false);
          // lone sentinel: preceded by a gap, the cluster is just it, followed by a gap (k>0 and pend[k-1]<0)
          lone = (k==cs) && hadGap && k>0 && pend[k-1]<0;
          if(strict||!lone){ peelAt(k); done=false; }
          break; }
        if(k==0||pend[k-1]<0) break; k--; }
      if(done){ // also the token right after the cluster must not be a sentinel touching it
        if(k>0 && isS(pend[k-1]) ){ peelAt(k-1); continue; }
        return; }
      (void)i; } }
  static void pushGap(vector<ll>&v,ll g){ if(g>0) push(v,-g); }
  static void push(vector<ll>&v,ll x){ if(x<0&&!v.empty()&&v.back()<0) v.back()+=x; else v.push_back(x); }
  ll gapAt(size_t i,int p){ // interior gap before entry i (i>=1) at parity p
    const Ent&e=dq[i]; if(p==0) return e.g0; return e.g0+dq[i-1].dR[0]+e.dL[0]; }
  ll interiorCost(size_t i,int p){ return 6*gapAt(i,p)+4*gapAt(i,1-p); }
  void addSums(size_t i,int sign){ for(int p=0;p<2;p++){ ll c=dq[i].cost[p]; if(i>=1) c+=interiorCost(i,p); Csum[p]+=sign*c; } }
  bool makeEnt(const vector<ll>&form,int par,Ent&e){ // form = current form at parity par
    const Res&r1=local('M','p',form); if(r1.halt||!r1.passes||r1.body.empty()||r1.body[0]<0||r1.body.back()<0) return false;
    if(r1.n000) return false; const Res&r2=local('M','p',r1.body); if(r2.n000||r2.halt||!r2.passes||r2.body!=form||r1.dL+r2.dL!=-1||r1.dR+r2.dR!=1) return false;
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
    if(dq.size()>=FZMIN){
      // split off the tail entries whose gap before them is <1 at this parity (keep the sentinel followed by a gap)
      vector<ll> tailfw; { vector<vector<ll>> parts; ll gfound=0; size_t taken=0;
        while(dq.size()>=2 && taken<64){ size_t k=dq.size()-1; ll g=gapAt(k,P); parts.push_back(dq[k].f[P]); addSums(k,-1); dq.pop_back(); taken++; if(g>=1){ gfound=g; break; } }
        if(gfound>=1) tailfw.push_back(-gfound);
        for(size_t i=parts.size();i-->0;) for(ll x:parts[i]) tailfw.push_back(x); }
      if(dq.size()>=FZMIN/2 && !tailfw.empty() && tailfw[0]<0){
        for(size_t i=tailfw.size();i-->0;) push(pend,tailfw[i]);
        size_t id=0; while(id<fz.size()&&fz[id].used) id++; if(id==fz.size()) fz.emplace_back();
        Fz&F=fz[id]; F.d.swap(dq); dq.clear(); F.Cs[0]=Csum[0]; F.Cs[1]=Csum[1]; F.Pf=P; F.used=true;
        pend.push_back(SENT+(ll)id); pushGap(pend,headgap); Csum[0]=Csum[1]=0; return; }
      // fall back: put the tail tokens back as an entry list is not possible; append them after the flushed tokens
      vector<ll> fw0; for(size_t i=0;i<dq.size();i++){ if(i) pushGap(fw0,gapAt(i,P)); for(ll x:dq[i].f[P]) fw0.push_back(x); }
      for(ll x:tailfw) push(fw0,x);
      for(size_t i=fw0.size();i-->0;) push(pend,fw0[i]); pushGap(pend,headgap); dq.clear(); Csum[0]=Csum[1]=0; return; }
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
      if(!pend.empty()&&isS(pend.back())) peelAt(pend.size()-1);
      if(pend.empty()){ right='e'; r=&local(left,'e',win); return; }
      ll gt=-pend.back(); right='f'; r=&local(left,'f',win);
      if(r->halt) return;
      if(r->passes && r->beyond < 4*min(gt,(ll)PAD)-1 && gt+r->dR>=1 && r->dR>-PAD) return;
      guardTop(true); win.push_back(pend.back()); pend.pop_back(); while(!pend.empty()&&pend.back()>=0){ win.push_back(pend.back()); pend.pop_back(); }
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
    acc+=rg->n-(6*PAD+4*(PAD+rg->dR+1))-20; n000+=rg->n000; ll carry=rg->dR; vector<ll> newgad=rg->body;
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
      guardTop(false);
      if(pend.size()>=3 && pend.back()<0 && isS(pend[pend.size()-2]) && canDq && outp.empty()){
        if(adopt(staged,carry,acc,Pn)) continue;
        materializeAt(pend.size()-2,4); }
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
      n000+=r->n000;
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
    if(!pend.empty()&&isS(pend.back())) materializeAt(pend.size()-1,6);
    if(!pend.empty()){ pend.back()-=carry; if(pend.back()==0) pend.pop_back(); else if(pend.back()>0){ fprintf(stderr,"neg tail\n"); exit(6);} }
    for(size_t i=outp.size();i-->0;) push(pend,outp[i]);
    // gadget: if deque empty and pend starts with a block (gap 0) -> merge into gadget; if deque non-empty and headgap==0 -> merge front
    gad=newgad;
    P=Pn;
    normalize();
    steps+=acc; cycles++; return true; }
  // the head reaches a frozen row (pend: ..., gapAfter, SENT, gapBefore): pass it whole and make it the deque
  bool adopt(vector<pair<vector<ll>,ll>>&staged,ll&carry,ll&acc,int&Pn){
    size_t n=pend.size(); ll gap=-pend[n-1]; ll id=pend[n-2]-SENT; Fz&F=fz[id]; int Pf=F.Pf; int Pnew=1-Pf;
    ll ngJ=gap+carry+F.d[0].dL[Pf]; if(ngJ<0) return false;
    // items in front of F after this cycle: the active deque (post forms) then the staged clusters
    vector<pair<vector<ll>,ll>> L;
    for(size_t i=0;i<dq.size();i++) L.push_back({dq[i].f[Pn], i? gapAt(i,Pn) : headgap});
    for(auto&x:staged) L.push_back(x);
    // build entries at label Pnew and check the gaps, front to back; the gap after item j is L[j+1].second (or ngJ)
    vector<Ent> E(L.size());
    for(size_t j=0;j<L.size();j++){ if(!makeEnt(L[j].first,Pnew,E[j])) return false; }
    deque<Ent>&D=F.d;
    for(size_t j=L.size();j-->0;){ const Ent&nx = j+1<L.size()? E[j+1] : D[0]; ll g = j+1<L.size()? L[j+1].second : ngJ;
      ll g0= Pnew==0? g : g-E[j].dR[0]-nx.dL[0]; ll g1=g0+E[j].dR[0]+nx.dL[0]; if(g0<1||g1<1) return false; }
    // commit: cost of passing F this cycle
    acc+=6*gap+4*ngJ+F.Cs[Pf]; carry=D.back().dR[Pf];
    pend.pop_back(); pend.pop_back();
    // new deque = E + F, label Pnew; Csum from F's sums plus the new items
    dq.clear(); dq.swap(D); F.used=false; Csum[0]=F.Cs[0]; Csum[1]=F.Cs[1];
    int Psave=P; P=Pnew;
    for(size_t j=L.size();j-->0;){ ll g = j+1<L.size()? L[j+1].second : ngJ; // gap between E[j] and current front at label Pnew
      Ent e=E[j]; Ent&old=dq[0]; ll g0= Pnew==0? g : g-e.dR[0]-old.dL[0];
      addSums(0,-1); old.g0=g0; e.g0=0; dq.push_front(e); addSums(0,1); addSums(1,1); }
    headgap = L.empty()? ngJ : L[0].second;
    P=Psave; Pn=Pnew; staged.clear(); adopts++;
    return true; }
  void normalize(){
    while(true){
      if(!dq.empty()){ if(headgap==0){ for(ll x:dq[0].f[P]) gad.push_back(x); popFront(); continue; } break; }
      if(!pend.empty()&&isS(pend.back())){ materializeAt(pend.size()-1,5); continue; }
      if(!pend.empty()&&pend.back()>=0){ while(!pend.empty()&&pend.back()>=0){ gad.push_back(pend.back()); pend.pop_back(); } continue; }
      break; }
    // pend must start with a gap if deque non-empty and pend non-empty: if pend.back()>=0 -> pull last entry out

  }
  // the gadget cluster does not pass: pmc-style window from the gadget
  bool turnAt(bool,vector<ll>,int,int){
    vector<ll> win=gad; const Res* r; char right; growWindow('G',win,r,right);
    if(r->halt){ halted=true; return false; }
    steps+=r->n; n000+=r->n000; ll carry=r->dR; emits++;
    vector<ll> body=r->body;
    if(!pend.empty()&&isS(pend.back())) materializeAt(pend.size()-1,6);
    if(!pend.empty()){ pend.back()-=carry; if(pend.back()==0) pend.pop_back(); }
    // body[0] is the new gadget block; the rest goes on pend
    gad.clear(); gad.push_back(body[0]);
    for(size_t i=body.size();i-->1;) push(pend,body[i]);
    P^=1; normalize(); cycles++; nearmiss(); return true; }
  u64 nmFused=0,nmStage[4]={0,0,0,0}; int nmPrev=0; string nmLog; u64 nmLogN=0;
  void nearmiss(){
    // tokens after the gadget: dq is empty after an emission; scan the first tokens of pend (front = back of vector)
    vector<ll> v; v.push_back(gad.empty()?-99:gad[0]); for(size_t i=pend.size(); i-->0 && v.size()<64;){ if(isS(pend[i])){ vector<ll> fw; const Fz&F=fz[pend[i]-SENT]; for(size_t q=0;q<F.d.size()&&fw.size()<80;q++){ if(q){ ll g=gapAtD(F.d,q,F.Pf); if(g>0) fw.push_back(-g);} for(ll x:F.d[q].f[F.Pf]) fw.push_back(x);} for(ll x:fw){ if(v.size()>=64) break; v.push_back(x);} } else v.push_back(pend[i]); }
    // frozen runner = second even nonnegative token after position 0
    int seen=0; size_t k=0; for(size_t i=1;i<v.size();i++){ if(v[i]>=0 && v[i]%2==0){ seen++; if(seen==2){k=i;break;} } }
    if(k && (v[k]==0||v[k]==4)) nmFused++;
    int st=0; for(size_t i=1;i+1<v.size();i++){ if(v[i]>=0&&v[i+1]==0){ int s2= v[i]==2?1: v[i]==1?2: v[i]==0?3:0; if(s2>st) st=s2; } }
    int rising= st>nmPrev; nmPrev=st; if(rising) nmStage[st]++;
    if(rising && nmLogN<2000){ nmLogN++; char b[128]; snprintf(b,sizeof b,"stage%d emit=%llu steps=%llu :",st,emits,steps); nmLog+=b; for(size_t i=0;i<v.size()&&i<40;i++){ snprintf(b,sizeof b," %lld",v[i]); nmLog+=b; } nmLog+="\n"; }
  }
  vector<ll> tokens(){ vector<ll> v=gad; for(size_t i=0;i<dq.size();i++){ ll g= i? gapAt(i,P):headgap; pushGap(v,g); for(ll x:dq[i].f[P]) push(v,x); } for(size_t i=pend.size();i-->0;){ if(isS(pend[i])){ vector<ll> fw; fzTokens(fz[pend[i]-SENT],fw); for(ll x:fw) push(v,x);} else push(v,pend[i]); } return v; }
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

static string summary(Model2&M){
  vector<ll> v=M.tokens(); ll cells=0; map<ll,ll> hist; ll runners=0, maxgap=0, bgblocks=0;
  for(size_t i=0;i<v.size();i++){ ll b=v[i]; if(b<0){ cells+=4*(-b); bgblocks+=-b; maxgap=max(maxgap,-b);} else { cells+=b+1; if(i>0){ hist[b]++; if(b%2==0) runners++; } } }
  // trailing periodic part (crystal): smallest period p<=16 with the most repeats at the end
  ll bestLen=0, bestP=0; size_t n=v.size();
  for(size_t p=1;p<=16&&p<=n;p++){ size_t k=0; while(k+p<n && v[n-1-k]==v[n-1-k-p]) k++; if((ll)(k+p)>bestLen && k>=p){ bestLen=k+p; bestP=p; } }
  ll ccells=0; for(size_t i=n-bestLen;i<n;i++){ ll b=v[i]; ccells+= b<0? 4*(-b) : b+1; }
  char buf[512]; string h; for(auto&kv:hist){ snprintf(buf,sizeof buf,"%lld:%lld ",kv.first,kv.second); h+=buf; }
  string head; for(size_t i=0;i<v.size()&&head.size()<60;i++){ ll b=v[i]; if(b<0){ snprintf(buf,32,b==-1?".":"(%lld)",-b); head+=buf; } else { snprintf(buf,32,b<10?"%lld":"[%lld]",b); head+=buf; } }
  snprintf(buf,sizeof buf,"steps=%llu cycles=%llu cells=%lld tokens=%zu bgblocks=%lld runners(even blocks)=%lld maxgap=%lld crystal(period %lld tokens, %lld cells) emits=%llu n000inside=%llu nm(fused,2_0,1_0,0_0)=%llu,%llu,%llu,%llu | ",M.steps,M.cycles,cells,v.size(),bgblocks,runners,maxgap,bestP,ccells,M.emits,M.n000,M.nmFused,M.nmStage[1],M.nmStage[2],M.nmStage[3]);
  return string(buf)+"blocks "+h+"| head "+head; }
static void writeFile(const string&path,const string&data){ string tmp=path+".tmp"; FILE*f=fopen(tmp.c_str(),"w"); fwrite(data.data(),1,data.size(),f); fflush(f); fclose(f); rename(tmp.c_str(),path.c_str()); }
int main(int argc,char**argv){
  // usage: pmc3 START_STATE TARGET_STEPS [SUMMARIES_PER_DECADE]
  int s0=atoi(argv[1]); double target=atof(argv[2]); int per=argc>3?atoi(argv[3]):8;
  const char* ck=getenv("LR_CKPT"); string ckdir= ck? ck : "./ckpt"; mkdir(ckdir.c_str(),0755);
  const char* dl=getenv("LR_DEADLINE"); double deadline= dl? atof(dl) : 1e18;
  Model2 M; string sums; double nextSum=1e6;
  string st=ckdir+"/state.txt";
  FILE*f=fopen(st.c_str(),"r");
  if(f){ unsigned long long a,b,c,d,e; ll nt; if(fscanf(f,"%llu %llu %llu %llu %llu %lf %lld",&a,&b,&c,&d,&e,&nextSum,&nt)!=7){ fprintf(stderr,"bad state\n"); return 2; }
    vector<ll> v(nt); for(ll i=0;i<nt;i++) if(fscanf(f,"%lld",&v[i])!=1){ fprintf(stderr,"bad state tokens\n"); return 2; } fclose(f);
    M.gad={v[0]}; M.pend.clear(); for(size_t i=v.size();i-->1;) M.pend.push_back(v[i]); M.steps=a; M.cycles=b; M.n000=c; M.emits=d; M.flushes=e; M.normalize();
    FILE*g=fopen((ckdir+"/summary.txt").c_str(),"r"); if(g){ char buf[1<<16]; size_t k; while((k=fread(buf,1,sizeof buf,g))>0) sums.append(buf,k); fclose(g);} 
    fprintf(stderr,"resumed at steps=%llu\n",M.steps);
    FILE*h=fopen((ckdir+"/nearmiss.txt").c_str(),"r"); if(h){ unsigned long long a0,a1,a2,a3,a4,a5,a6; if(fscanf(h,"%llu %llu %llu %llu %llu %llu %llu\n",&a0,&a1,&a2,&a3,&a4,&a5,&a6)==7){ M.nmFused=a0; M.nmStage[0]=a1;M.nmStage[1]=a2;M.nmStage[2]=a3;M.nmStage[3]=a4; M.nmLogN=a5; (void)a6; char buf[1<<16]; size_t k; while((k=fread(buf,1,sizeof buf,h))>0) M.nmLog.append(buf,k);} fclose(h);} 
  } else rawstart2(s0,100000,M);
  time_t lastck=time(0);
  auto checkpoint=[&](){ string data; char buf[256]; snprintf(buf,sizeof buf,"%llu %llu %llu %llu %llu %.17g ",M.steps,M.cycles,M.n000,M.emits,M.flushes,nextSum); data=buf;
    vector<ll> v=M.tokens(); data+=to_string(v.size()); for(ll x:v){ data+=' '; data+=to_string(x);} data+='\n';
    writeFile(ckdir+"/summary.txt",sums); writeFile(st,data);
    { char hb[256]; snprintf(hb,sizeof hb,"%llu %llu %llu %llu %llu %llu %llu\n",M.nmFused,M.nmStage[0],M.nmStage[1],M.nmStage[2],M.nmStage[3],M.nmLogN,M.emits); writeFile(ckdir+"/nearmiss.txt",string(hb)+M.nmLog); }
    snprintf(buf,sizeof buf,"steps=%.4g cycles=%llu n000inside=%llu tokens=%zu\n",(double)M.steps,M.cycles,M.n000,v.size()); writeFile(ckdir+"/PROGRESS",buf); };
  // optional frame dump for tools/particles (block lists at sweep starts): PMC_FRAMES=FILE, PMC_FRAME_FROM=STEPS,
  // PMC_FRAME_EVERY=CYCLES, PMC_FRAME_MAX=N; each line "steps cycles ntokens tokens..." (tokens as in state.txt);
  // the run stops after N frames.  Without PMC_FRAMES nothing changes.
  const char* fr=getenv("PMC_FRAMES"); FILE* ff= fr? fopen(fr,"w") : 0;
  double ffrom= getenv("PMC_FRAME_FROM")? atof(getenv("PMC_FRAME_FROM")) : 0;
  u64 fevery= getenv("PMC_FRAME_EVERY")? strtoull(getenv("PMC_FRAME_EVERY"),0,10) : 1, fmax= getenv("PMC_FRAME_MAX")? strtoull(getenv("PMC_FRAME_MAX"),0,10) : 1000, fn=0, fseen=0;
  while((double)M.steps<target){
    if(ff && (double)M.steps>=ffrom && fseen++%fevery==0){ vector<ll> v=M.tokens(); fprintf(ff,"%llu %llu %zu",M.steps,M.cycles,v.size()); for(ll x:v) fprintf(ff," %lld",x); fprintf(ff,"\n");
      if(++fn>=fmax){ fclose(ff); printf("FRAMES %llu\n",fn); return 0; } }
    if((double)M.steps>=nextSum){ sums+=summary(M)+"\n"; nextSum*=pow(10.0,1.0/per); }
    if(!M.cycle()){ sums+="HALT in a local rule at cycle "+to_string(M.cycles)+" steps~"+to_string(M.steps)+"\n"; checkpoint(); writeFile(ckdir+"/RESULT.txt","HALT\n"); printf("HALT\n"); return 0; }
    if((M.cycles&1023)==0){ time_t now=time(0); if(now-lastck>=300 || now>=deadline-90){ checkpoint(); lastck=now; } }
  }
  fprintf(stderr,"FZ adopts %llu mats %llu peels %llu flushes %llu\n",M.adopts,M.mats,M.peels,M.flushes);
  sums+=summary(M)+"\n"; checkpoint(); writeFile(ckdir+"/RESULT.txt","no halt up to target\n"); printf("DONE %s\n",summary(M).c_str()); return 0; }
