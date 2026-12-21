// FAR closure of busycoq BB6 verify/CTL.v (module FAR), event for event, for a lazily computed DFA.
// The tape left of the head is exact (a stack); the tape from the head cell to the right is abstracted by the state
// of a DFA read from the blank far right end toward the head, starting in state 0 with delta(0,0)=0.
// Events (names as in CTL.v): h2s(q,r) h3s(w,(q,r)) ret2 ret3 retL pre23 pre32 pre33 pre3L dfa_trans.
// Returns 0 = closed (no halting configuration reachable), 1 = a halting transition is reachable, 2 = limit.
#pragma once
#include <bits/stdc++.h>
struct FarTM { int ns; int w[8][2], d[8][2], n[8][2]; }; // d: +1 R, -1 L; n: -1 halt
struct FarResult { int status; long long events; long long dfaStates; };
// delta(r, b) -> new DFA state id (ids are small non-negative ints).
template<class Delta>
FarResult far_closure(const FarTM& tm, Delta delta, long long maxEvents, long long maxDfa, long long* dfaCount) {
  typedef long long ll;
  auto H2=[&](ll q,ll r){ return q+8*r; }; auto H3=[&](ll w,ll h2){ return w+2*h2; };
  struct PH { size_t operator()(const std::pair<ll,ll>&x) const { return (size_t)(x.first*0x9E3779B97F4A7C15ULL ^ (x.second+0x7f4a7c15ULL)*0xC2B2AE3D27D4EB4FULL); } };
  struct HS { std::vector<uint64_t> t; size_t n=0; HS(){ t.assign(1<<20,~0ULL);} 
    static uint64_t h(uint64_t x){ x^=x>>33; x*=0xff51afd7ed558ccdULL; x^=x>>33; x*=0xc4ceb9fe1a85ec53ULL; x^=x>>33; return x; }
    bool ins(uint64_t k){ if(2*(n+1)>t.size()) grow(); size_t m=t.size()-1, i=h(k)&m; while(t[i]!=~0ULL){ if(t[i]==k) return false; i=(i+1)&m; } t[i]=k; n++; return true; }
    bool has(uint64_t k) const { size_t m=t.size()-1, i=h(k)&m; while(t[i]!=~0ULL){ if(t[i]==k) return true; i=(i+1)&m; } return false; }
    void grow(){ std::vector<uint64_t> o; o.swap(t); t.assign(o.size()*2,~0ULL); size_t m=t.size()-1; for(uint64_t k:o) if(k!=~0ULL){ size_t i=h(k)&m; while(t[i]!=~0ULL) i=(i+1)&m; t[i]=k; } }
    size_t size() const { return n; } } ev;
  auto PK=[&](ll a,int ty,ll b)->uint64_t{ if(a>=(1LL<<27)||b>=(1LL<<32)){ fprintf(stderr,"overflow\n"); exit(3);} return ((uint64_t)((a<<4)|ty)<<32)|(uint64_t)b; };
  std::deque<uint64_t> todo;
  enum {H2S,H3S,RET2,RET3,RETL,PRE23,PRE32,PRE33,PRE3L,DT};
  typedef std::pair<ll,ll> E; E cur{-1,-1}, cur2{-1,-1}; bool trace=getenv("FARTRACE")!=nullptr;
  std::unordered_map<E,std::pair<E,E>,PH> par;
  static FILE* flog=getenv("FARLOG")?fopen(getenv("FARLOG"),"w"):nullptr; static ll flogn=0, flogmax=getenv("FARLOGN")?atoll(getenv("FARLOGN")):5000000;
  auto ins=[&](int ty,ll a,ll b){ uint64_t k=PK(a,ty,b); if(ev.ins(k)){ todo.push_back(k); if(trace) par[{(a<<4)|ty,b}]={cur,cur2}; if(flog && flogn++<flogmax) fprintf(flog,"%d %lld %lld %lld %lld %lld %lld\n",ty,a,b,cur.first,cur.second,cur2.first,cur2.second); } };
  auto has=[&](int ty,ll a,ll b){ return ev.has(PK(a,ty,b)); };
  std::unordered_map<uint32_t,std::vector<uint32_t>> ret2m,ret3m,pre23m,pre32m,pre33m,dtm,rsm;
  bool fail=false;
  auto tmget=[&](int q,int w,int&w0,int&d,int&q0){ if(tm.n[q][w]<0) return false; w0=tm.w[q][w]; d=tm.d[q][w]; q0=tm.n[q][w]; return true; };
  if(delta(0,0)!=0) return {1,0,0};
  ins(PRE3L,H3(0,H2(0,0)),0); ins(DT,0,0);
  E failAt{-1,-1}; int failQ=-1, failW=-1;
  auto onH2pop=[&](ll q,ll r,ll w,ll r0){ int w0,d,q0; if(!tmget(q,w,w0,d,q0)){ fail=true; failAt=cur; failQ=q; failW=w; return; }
    if(d<0){ ll r1=delta(r0,w0); ins(DT,r1,w0+2*r0); ins(RET2,H2(q,r),H2(q0,r1)); }
    else ins(PRE32,H3(w0,H2(q0,r0)),H2(q,r)); };
  auto onH3back=[&](ll w,ll a,ll q,ll r){ int w0,d,q0; if(!tmget(q,w,w0,d,q0)){ fail=true; failAt=cur; failQ=q; failW=w; return; }
    if(d<0){ ll r0=delta(r,w0); ins(DT,r0,w0+2*r); ins(RET3,H3(w,a),H2(q0,r0)); }
    else ins(PRE33,H3(w0,H2(q0,r)),H3(w,a)); };
  auto onRetL=[&](ll q,ll r){ int w0,d,q0; if(!tmget(q,0,w0,d,q0)){ fail=true; failAt=cur; failQ=q; failW=0; return; }
    if(d<0){ ll r0=delta(r,w0); ins(DT,r0,w0+2*r); ins(RETL,H2(q0,r0),0); }
    else ins(PRE3L,H3(w0,H2(q0,r)),0); };
  ll steps=0;
  while(!todo.empty() && !fail){
    uint64_t xk=todo.front(); todo.pop_front(); ll b=(ll)(xk&0xffffffffULL); ll a=(ll)((xk>>32)>>4); int ty=(int)((xk>>32)&15); cur={(a<<4)|ty,b}; cur2={-1,-1};
    if(++steps>maxEvents || *dfaCount>maxDfa) return {2,(ll)ev.size(),*dfaCount};
    switch(ty){
    case H2S: { ll q=a%8, r=a/8; auto it=dtm.find(r); if(it!=dtm.end()){ auto v=it->second; for(ll e:v){ cur2={(r<<4)|DT,e}; onH2pop(q,r,e%2,e/2);} } rsm[r].push_back(q); break; }
    case H3S: { ins(PRE23,a/2,a%2); break; }
    case RET2: { auto it=pre23m.find(a); if(it!=pre23m.end()){ auto v=it->second; for(ll w:v){ cur2={(a<<4)|PRE23,w}; onH3back(w,a,b%8,b/8);} } ret2m[a].push_back(b); break; }
    case RET3: { if(has(PRE3L,a,0)){ cur2={(a<<4)|PRE3L,0}; ins(RETL,b,0);}
      { auto it=pre33m.find(a); if(it!=pre33m.end()){ auto v=it->second; for(ll a0:v){ cur2={(a<<4)|PRE33,a0}; ins(RET3,a0,b);} } }
      { auto it=pre32m.find(a); if(it!=pre32m.end()){ auto v=it->second; for(ll a0:v){ cur2={(a<<4)|PRE32,a0}; ins(RET2,a0,b);} } }
      ret3m[a].push_back(b); break; }
    case RETL: { onRetL(a%8,a/8); break; }
    case PRE23: { ins(H2S,a,0); auto it=ret2m.find(a); if(it!=ret2m.end()){ auto v=it->second; for(ll bb:v){ cur2={(a<<4)|RET2,bb}; onH3back(b,a,bb%8,bb/8);} } pre23m[a].push_back(b); break; }
    case PRE32: { ins(H3S,a,0); auto it=ret3m.find(a); if(it!=ret3m.end()){ auto v=it->second; for(ll bb:v){ cur2={(a<<4)|RET3,bb}; ins(RET2,b,bb);} } pre32m[a].push_back(b); break; }
    case PRE33: { ins(H3S,a,0); auto it=ret3m.find(a); if(it!=ret3m.end()){ auto v=it->second; for(ll bb:v){ cur2={(a<<4)|RET3,bb}; ins(RET3,b,bb);} } pre33m[a].push_back(b); break; }
    case PRE3L: { ins(H3S,a,0); auto it=ret3m.find(a); if(it!=ret3m.end()){ auto v=it->second; for(ll bb:v){ cur2={(a<<4)|RET3,bb}; ins(RETL,bb,0);} } break; }
    case DT: { ll r=a; auto it=rsm.find(r); if(it!=rsm.end()){ auto v=it->second; for(ll q:v){ cur2={((q+8*r)<<4)|H2S,0}; onH2pop(q,r,b%2,b/2);} } dtm[r].push_back(b); break; }
    }
  }
  if(fail && trace){
    const char* nm[]={"h2s","h3s","ret2","ret3","retL","pre23","pre32","pre33","pre3L","dfa"};
    auto show=[&](E e){ int ty=e.first&15; ll a=e.first>>4, b=e.second; char buf[200];
      auto h2=[&](ll x){ return std::to_string(x%8)+"/"+std::to_string(x/8); };
      auto h3=[&](ll x){ return std::to_string(x%2)+","+h2(x/2); };
      std::string A,B; switch(ty){ case 0: A=h2(a); break; case 1: A=h3(a); break; case 2: A=h2(a); B=h2(b); break; case 3: A=h3(a); B=h2(b); break;
        case 4: A=h2(a); break; case 5: A=h2(a); B=std::to_string(b); break; case 6: A=h3(a); B=h2(b); break; case 7: A=h3(a); B=h3(b); break;
        case 8: A=h3(a); break; default: A=std::to_string(a); B=std::to_string(b%2)+","+std::to_string(b/2); }
      snprintf(buf,sizeof buf,"%s(%s%s%s)",nm[ty],A.c_str(),B.size()?" ; ":"",B.c_str()); return std::string(buf); };
    fprintf(stderr,"halting transition q=%d w=%d reached from:\n",failQ,failW);
    E e=failAt; int k=0; while(e.first!=-1 && k<20000){ fprintf(stderr,"  %s\n",show(e).c_str()); e=par[e].first; k++; }
  }
  if(flog){ if(fail) fprintf(flog,"FAIL %lld %lld %lld %lld %d %d\n",failAt.first,failAt.second,cur2.first,cur2.second,failQ,failW); fclose(flog);} 
  return {fail?1:0,(ll)ev.size(),*dfaCount};
}
inline FarTM far_parse(const std::string& M, bool mirror) {
  FarTM t; t.ns=(int)(M.size()+1)/7;
  for(int s=0;s<t.ns;s++) for(int b=0;b<2;b++){ std::string x=M.substr(7*s+3*b,3);
    if(x[0]=='-'||x[2]=='-'||x[2]=='Z'){ t.n[s][b]=-1; t.w[s][b]=1; t.d[s][b]=1; continue; }
    t.w[s][b]=x[0]-'0'; t.d[s][b]=(x[1]=='R')?1:-1; if(mirror) t.d[s][b]=-t.d[s][b]; t.n[s][b]=x[2]-'A'; }
  return t;
}
