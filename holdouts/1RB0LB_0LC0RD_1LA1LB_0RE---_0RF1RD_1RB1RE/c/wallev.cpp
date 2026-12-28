// Event-by-event simulator of the separator lists (rules: py/separators.py) of the table 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE.
// build: clang++ -O2 -DW=250 -o wallev wallev.cpp    (W = most 64-bit words per integer; stops when they are used up)
// usage: wallev EVENTS "BOUNCE TOKENS" [CHECKFILE]; starts "1 .0 1" (1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE), "1 .0 1 .00 1" (the table above)
// ROUNDS=1 in the environment prints the moments without any wall (py/rounds.py reads them); W must stay below 256 for it.
// "@FILE" instead of a start continues from a saved state.txt.  "UNKNOWN wall 1" is a halt. Checkpoints go to $LR_CKPT if set (longrun).
#include <bits/stdc++.h>
using namespace std;
#ifndef W
#define W 4
#endif
// Integers: a machine word while |x| < 2^62, otherwise n limbs in two's complement (at most W), from free lists by size.
struct Big{ int n,k; uint64_t a[1]; }; static vector<Big*> pool[12]; static const long long LIM=1ll<<62; static bool full=false;
static Big* get(int n){ int k=1; while((2<<k)<n) k++; if(pool[k].empty()){ size_t z=(sizeof(Big)+8*(2<<k)+15)/16*16; char*b=(char*)malloc(z*64); for(int i=0;i<64;i++){ Big*q=(Big*)(b+z*i); q->k=k; pool[k].push_back(q);} } Big*b=pool[k].back(); pool[k].pop_back(); b->n=n; return b; }
static inline void put(Big*b){ pool[b->k].push_back(b); }
static inline Big* copy(const Big*o){ Big*b=get(o->n); memcpy(b->a,o->a,8*o->n); return b; }
struct I{ long long s; Big*p;
  I(long long x=0):s(x),p(nullptr){}
  I(const I&o):s(o.s),p(o.p?copy(o.p):nullptr){}
  I(I&&o)noexcept:s(o.s),p(o.p){ o.p=nullptr; }
  ~I(){ if(p) put(p); }
  I& operator=(const I&o){ if(this==&o) return *this; s=o.s; if(o.p){ if(p&&(2<<p->k)>=o.p->n){ p->n=o.p->n; memcpy(p->a,o.p->a,8*o.p->n);} else { if(p)put(p); p=copy(o.p); } } else if(p){ put(p); p=nullptr; } return *this; }
  I& operator=(I&&o)noexcept{ swap(s,o.s); swap(p,o.p); return *this; }
  void norm(){ int n=p->n; uint64_t*a=p->a; while(n>1&&a[n-1]==(uint64_t)((int64_t)a[n-2]>>63)) n--; p->n=n; if(n==1){ long long v=(long long)a[0]; if(v<LIM&&v>-LIM){ s=v; put(p); p=nullptr; } } }
  I& add(const I&o,bool sub){ if(!p&&!o.p){ long long r=sub?s-o.s:s+o.s; if(r<LIM&&r>-LIM){ s=r; return *this; } } if(!o.p&&!o.s) return *this;
    uint64_t sa=s,sb=o.s; const uint64_t*a=p?p->a:&sa,*b=o.p?o.p->a:&sb; int na=p?p->n:1,nb=o.p?o.p->n:1,n=max(na,nb)+1; Big*r=p&&(2<<p->k)>=n?p:get(n); uint64_t fa=(int64_t)a[na-1]>>63,fb=(int64_t)b[nb-1]>>63,m=sub?~0ull:0; unsigned long long c=sub;
    int q=min(na,nb); for(int i=0;i<q;i++) r->a[i]=__builtin_addcll(a[i],b[i]^m,c,&c); for(int i=q;i<n;i++) r->a[i]=__builtin_addcll(i<na?a[i]:fa,(i<nb?b[i]:fb)^m,c,&c);
    if(r!=p){ if(p) put(p); p=r; } p->n=n; norm(); if(p&&p->n>W) full=true; return *this; }
  I& operator+=(const I&o){ return add(o,false); } I& operator-=(const I&o){ return add(o,true); }
  bool neg()const{ return p? p->a[p->n-1]>>63 : s<0; }
  bool zero()const{ return !p&&!s; }
  void half(){ if(!p){ s>>=1; return; } uint64_t*a=p->a; int n=p->n; for(int i=0;i<n;i++) a[i]=(a[i]>>1)|(i+1<n? a[i+1]<<63:(a[i]&(1ull<<63))); norm(); }
  bool odd()const{ return (p?p->a[0]:(uint64_t)s)&1; }
  uint64_t limb(int i)const{ return p?(i<p->n?p->a[i]:(uint64_t)((int64_t)p->a[p->n-1]>>63)): i? (s<0?~0ull:0):(uint64_t)s; }
};
static inline I operator+(I x,const I&y){x+=y;return x;} static inline I operator-(I x,const I&y){x-=y;return x;}
static inline bool operator<(const I&x,const I&y){ if(!x.p&&!y.p) return x.s<y.s; bool u=x.neg(),v=y.neg(); if(u!=v) return u; if(!x.p) return !v; if(!y.p) return u; if(x.p->n!=y.p->n) return (x.p->n<y.p->n)!=u; for(int i=x.p->n-1;i>=0;i--) if(x.p->a[i]!=y.p->a[i]) return x.p->a[i]<y.p->a[i]; return false; }
static long double ld(const I&x){ long double r=0; for(int i=x.p?x.p->n-1:0;i>=0;i--) r=r*18446744073709551616.0L+x.limb(i); return r; }
struct Raw{ uint64_t a[W+2]; }; static Raw raw(const I&x){ Raw r; for(int i=0;i<W+2;i++) r.a[i]=x.limb(i); return r; } static I cook(const Raw&r){ I x; x.p=get(W+2); for(int i=0;i<W+2;i++) x.p->a[i]=r.a[i]; x.norm(); return x; }
static string str(const I&y){ if(y.neg()) return "-"+str(I(0)-y); if(!y.p) return to_string(y.s); Raw x=raw(y); string r; int t=W-1; while(t>=0){ while(t>=0&&!x.a[t]) t--; if(t<0) break; unsigned __int128 c=0; for(int i=t;i>=0;i--){ c=(c<<64)|x.a[i]; x.a[i]=(uint64_t)(c/1000000000000000000ull); c%=1000000000000000000ull; } while(t>=0&&!x.a[t]) t--; string q=to_string((uint64_t)c); if(t>=0) q=string(18-q.size(),'0')+q; reverse(q.begin(),q.end()); r+=q; } reverse(r.begin(),r.end()); return r; }
static string hex(const I&y){ if(y.neg()) return "-"+hex(I(0)-y); char b[20]; if(!y.p){ snprintf(b,20,"x%llx",y.s); return b; } string r="x"; bool on=false; for(int i=y.p->n-1;i>=0;i--) if(on||y.p->a[i]||!i){ snprintf(b,20,on?"%016llx":"%llx",(unsigned long long)y.p->a[i]); on=true; r+=b; } return r; }
static I parse(const string&s){ Raw r; memset(&r,0,sizeof r); if(s[0]=='x'){ int n=s.size(); for(int k=0;k<n-1;k++){ char c=s[n-1-k]; r.a[k/16]|=(uint64_t)(c<='9'?c-'0':c-'a'+10)<<(4*(k%16)); } } else for(char c:s){ unsigned __int128 q=c-'0'; for(int i=0;i<W;i++){ q+=(unsigned __int128)r.a[i]*10; r.a[i]=(uint64_t)q; q>>=64; } } return cook(r); }
static I INF;
struct N{ I v,mn[2],ad[2]; int l,r,sz; uint32_t p; };
static vector<N> P; static vector<int> fr; static uint64_t rs=88172645463325252ull;
static uint32_t rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>32; }
static int mk(const I&v){ int i; if(fr.size()){i=fr.back();fr.pop_back();} else {i=P.size();P.emplace_back();} N&n=P[i]; n.v=n.mn[0]=v; n.mn[1]=INF; n.ad[0]=n.ad[1]=I(0); n.l=n.r=0;n.sz=1;n.p=rnd(); return i; }
static void app(int i,const I&e,const I&o){ if(!i)return; N&n=P[i]; n.ad[0]+=e;n.ad[1]+=o; n.mn[0]+=e; if(n.sz>1) n.mn[1]+=o; n.v+=(P[n.l].sz&1)?o:e; }
static void push(int i){ N&n=P[i]; if(n.ad[0].zero()&&n.ad[1].zero()) return; I e=n.ad[0],o=n.ad[1]; app(n.l,e,o); if((P[n.l].sz+1)&1) app(n.r,o,e); else app(n.r,e,o); n.ad[0]=n.ad[1]=I(0); }
static void pull(int i){ N&n=P[i]; const N&a=P[n.l],&b=P[n.r]; n.sz=a.sz+b.sz+1; n.mn[0]=INF;n.mn[1]=INF; auto up=[&](int k,const I&x){ if(x<n.mn[k]) n.mn[k]=x; };
  if(n.l){ up(0,a.mn[0]); if(a.sz>1) up(1,a.mn[1]); } int q=a.sz&1; up(q,n.v); if(n.r){ up(q^1,b.mn[0]); if(b.sz>1) up(q,b.mn[1]); } }
static int mg(int a,int b){ if(!a)return b; if(!b)return a; if(P[a].p>P[b].p){ push(a); int x=mg(P[a].r,b); P[a].r=x; pull(a); return a;} push(b); int x=mg(a,P[b].l); P[b].l=x; pull(b); return b; }
static void sp(int t,int k,int&a,int&b){ if(!t){a=b=0;return;} push(t); if(P[P[t].l].sz>=k){ int x; sp(P[t].l,k,a,x); P[t].l=x; pull(t); b=t; } else { int x; sp(P[t].r,k-P[P[t].l].sz-1,x,b); P[t].r=x; pull(t); a=t; } }
static I popfront(int&t){ int a,b; sp(t,1,a,b); I v=P[a].v; fr.push_back(a); t=b; return v; }
static I popback(int&t){ int a,b; sp(t,P[t].sz-1,a,b); I v=P[b].v; fr.push_back(b); t=a; return v; }
// index of the last zero among odd positions, or -1
static int lastzero(int t){ int off=0,par=1; int best=-1; while(t){ push(t); N&n=P[t]; if((par==0||n.sz>1)? !n.mn[par].zero():true) return best; int ls=P[n.l].sz; int pr=(par+ls+1)&1; // parity needed in right part
    if(n.r && (pr==0||P[n.r].sz>1) && P[n.r].mn[pr].zero()){ off+=ls+1; t=n.r; par=pr; continue; }
    if((ls&1)==par && n.v.zero()) return off+ls; t=n.l; } return best; }
static void out(int t,vector<I>&o){ if(!t)return; push(t); out(P[t].l,o); o.push_back(P[t].v); out(P[t].r,o); }
struct F{ string w; I g; int t; };   // a wall, the first gap right of it, the other gaps up to the next wall
static vector<F> st; static int A=0; static I gs, nb; static unsigned long long ev=0; static map<string,unsigned long long> cnt;
static bool HX=false; static string S_(const I&x){ return HX?hex(x):str(x); }
static string dump(size_t lim=1e9){ vector<I> o; out(A,o); o.push_back(gs); string r="."; r+="0"; for(size_t i=0;i<o.size();i++){ if(i) r+=" .0"; r+=" "+S_(o[i]); }
  for(size_t j=st.size();j-->0&&lim;lim--){ r+=" ."+st[j].w+" "+S_(st[j].g); vector<I> q; out(st[j].t,q); for(auto&x:q) r+=" .0 "+S_(x);} return r; }
static string ck; static void wr(const string&n,const string&x){ string p=ck+"/"+n; FILE*f=fopen((p+".tmp").c_str(),"w"); fwrite(x.data(),1,x.size(),f); fclose(f); rename((p+".tmp").c_str(),p.c_str()); }
static string prog(){ char b[200]; snprintf(b,200,"events %.4e sweeps 10^%.2f walls %zu",(double)ev,(double)log10l(ld(nb)),st.size()); string r=b; for(auto&e:cnt) r+="; "+e.first+": "+to_string(e.second); return r; }
static void save(){ HX=true; string s=to_string(ev)+" "+hex(nb)+" "+dump()+"\n"; HX=false; for(auto&e:cnt) s+=e.first+"="+to_string(e.second)+"\n"; wr("PROGRESS",prog()); wr("state.txt",s); }
int main(int c,char**v){ // ev EVENTS "START" [CHKFILE]    START: bounce, then tokens
  { Raw q; memset(&q,0,sizeof q); q.a[W-1]=1ull<<62; INF=cook(q); } P.reserve(1<<16); P.emplace_back(); P[0].sz=0;P[0].l=P[0].r=0; P[0].mn[0]=P[0].mn[1]=INF;
  unsigned long long NE=strtod(v[1],0); string start=v[2]; if(getenv("LR_CKPT")||start[0]=='@'){ if(getenv("LR_CKPT")) ck=getenv("LR_CKPT"); string fn=ck+"/state.txt"; if(!ifstream(fn)&&start[0]=='@') fn=start.substr(1); ifstream f(fn); string l; if(getline(f,l)){ size_t p=l.find(' '); ev=stoull(l.substr(0,p)); start=l.substr(p+1); while(getline(f,l)){ p=l.find('='); cnt[l.substr(0,p)]=stoull(l.substr(p+1)); } fprintf(stderr,"resumed at event %llu\n",ev); } } time_t lastck=time(0);
  { istringstream f(start); string x; f>>x; nb=parse(x); f>>x; vector<I> cur; string wall=""; vector<F> fs; bool first=true; vector<vector<I>> g(1); vector<string> ws;
    while(f>>x){ if(x[0]=='.'){ if(x!=".0"){ ws.push_back(x.substr(1)); g.emplace_back(); } } else g.back().push_back(parse(x)); }
    for(size_t j=0;j<g[0].size();j++) A=mg(A,mk(g[0][j])); gs=popback(A);
    for(size_t j=ws.size();j-->0;){ F e; e.w=ws[j]; e.g=g[j+1][0]; e.t=0; for(size_t q=1;q<g[j+1].size();q++) e.t=mg(e.t,mk(g[j+1][q])); st.push_back(e);} }
  map<string,string> chk; if(c>3){ ifstream f(v[3]); string l; while(getline(f,l)){ auto p=l.find(':'); istringstream s(l); string a,b; s>>a>>b; chk[b]=l.substr(p+2);} } unsigned long long okc=0;
  time_t t0=time(0),tl=t0; I one(1);
  I nextchk; vector<I> cl; for(auto&e:chk) cl.push_back(parse(e.first)); sort(cl.begin(),cl.end()); size_t ci=0; while(ci<cl.size()&&!(nb<cl[ci]))ci++;
  for(;ev<NE;ev++){
    if(ck.size()&&!(ev&0xffff)&&time(0)-lastck>=240){ save(); lastck=time(0); }
    if((nb.neg())||full||(nb.p&&nb.p->n>=W)){ printf("integer range used up\n"); break; }
    // number of separators = size of A (gaps g0..g_{s-1}); make it odd
    if(!(P[A].sz&1)){ if(A){ int a,b; sp(A,1,a,b); app(a,one,I(0)); A=mg(mk(I(-1)),mg(a,b)); } else { gs+=one; A=mk(I(-1)); } }
    if(!st.size()&&getenv("ROUNDS")){ static double last=-9; double e=log10l(ld(nb)); if(e>last+0.5&&e>last*1.02+0.5) printf("clear e=%.2f ev=%llu gaps=%d\n",e,ev,(int)P[A].sz); last=e; }
    bool wl=st.size(); bool std=wl&&(st.back().w=="00"||st.back().w=="01"); I k(1);
    if(std){ F&f=st.back(); bool p1=f.w=="01"; k=INF; if(P[A].sz>1) k=P[A].mn[1]; I a=gs+gs; if(!p1)a-=one; if(a<k)k=a; I b=f.g+f.g; if(p1)b-=one; if(b<k)k=b; }
    if(ci<cl.size() && cl[ci]<nb+k) k=cl[ci]-nb;
    // k bounces: even gaps +k, odd gaps -k, g0 another k
    app(A,k,I(0)-k); { int a,b; sp(A,1,a,b); app(a,k,I(0)); A=mg(a,b); } gs-=k; nb+=k;
    bool appended=false;
    if(!wl){ // the right end: a new separator and a gap of 1
      if(gs.zero()){ F e; e.w="00"; e.g=one; e.t=0; st.push_back(e); gs=popback(A);  }   // gap gone: its two separators are a wall
      else { A=mg(A,mk(gs)); gs=one; } }
    else if(std){ F&f=st.back(); bool p1=f.w=="01"; I m=k; if(p1)m+=one; m.half(); gs+=m; f.g-=m; if(k.odd()) f.w=p1?"00":"01"; }
    else { F&f=st.back(); string w=f.w;
      if(w=="001") f.w="011"; else if(w=="011"){ f.w="0"; gs+=one; } else if(w=="000"){ f.w="0"; f.g+=one; }
      else if(w.substr(0,3)=="000"){ cnt["wall "+w]++; if(w.find('1')!=string::npos && w!="00001"){ printf("DANGER %s before bounce %s event %llu\n",w.c_str(),str(nb).c_str(),ev); }
        // the gap gs may be 0 now: merge below; the new block of length 1
        if(gs.zero()){ F e; e.w="00"; e.g=one; e.t=0; f.w=w.substr(3); st.push_back(e); gs=popback(A); goto zeros; }
        A=mg(A,mk(gs)); gs=one; f.w=w.substr(3); }
      else { printf("UNKNOWN wall %s at bounce %s event %llu\nSTATE %s %s\n",w.c_str(),str(nb).c_str(),ev,str(nb).c_str(),dump().c_str()); break; } }
   zeros:
    if(st.size()&&wl){ if(gs.zero()){ st.back().w="0"+st.back().w; gs=popback(A); }
      if(st.back().g.zero()){ F&f=st.back(); if(f.t){ f.w+="0"; f.g=popfront(f.t); } else if(st.size()>1){ F e=st[st.size()-2]; cnt["meets "+f.w+" + "+e.w]++; e.w=f.w+e.w; st.pop_back(); st.back()=e; } else { st.pop_back(); } } }
    while(true){ int z=(P[A].sz>1)?lastzero(A):-1; if(z<0) break; int a,b,d,e; sp(A,z,a,b); sp(b,1,d,e); fr.push_back(d);
      F f; f.w="00"; A=a; if(!e){ f.g=gs; f.t=0; } else { f.g=popfront(e); f.t=mg(e,mk(gs)); } gs=popback(A); st.push_back(f); }
    // a resolved wall opens the next stretch
    while(st.size()&&st.back().w=="0"){ F f=st.back(); st.pop_back(); A=mg(A,mk(gs)); if(f.t){ gs=popback(f.t); A=mg(mg(A,mk(f.g)),f.t);} else gs=f.g; }
    if(ci<cl.size()&&!(nb<cl[ci])){ string d=dump(); if(d!=chk[str(nb)]){ printf("MISMATCH at %s\n%s\n%s\n",str(nb).c_str(),d.substr(0,600).c_str(),chk[str(nb)].substr(0,600).c_str()); return 1;} okc++; ci++; if(ci==cl.size()) break; }
    if(!(ev&0xfffff)&&time(0)-tl>=30){ tl=time(0); fprintf(stderr,"# events %.3e bounce %.4Le (10^%.1Lf) walls %zu nodes %zu time %ld",(double)ev,ld(nb),log10l(ld(nb)),st.size(),P.size()-fr.size(),(long)(tl-t0)); for(auto&e:cnt) fprintf(stderr,"  %s: %llu",e.first.c_str(),e.second); fprintf(stderr,"\n"); }
  }
  if(ck.size()){ save(); HX=false; wr("RESULT",prog()+"\n"+(st.size()?"first wall "+st.back().w:"no wall")+"\nsweeps "+str(nb)+"\n"+dump(3).substr(0,4000)+"\n"); }
  printf("events %llu bounce %s (10^%.2Lf) checked %llu walls %zu time %ld\n",ev,str(nb).c_str(),log10l(ld(nb)),okc,st.size(),(long)(time(0)-t0)); for(auto&e:cnt) printf("  %s: %llu\n",e.first.c_str(),e.second);
  if(getenv("DUMP")) printf("STATE %s %s\n",str(nb).c_str(),dump().c_str());
}
