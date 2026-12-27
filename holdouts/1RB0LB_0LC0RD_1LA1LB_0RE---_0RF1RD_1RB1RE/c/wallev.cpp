// Event-by-event simulator of the separator lists (rules: py/separators.py) of the table 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE.
// build: clang++ -O2 -DW=32 -o wallev wallev.cpp    (W = 64-bit words per integer; stops when they are used up)
// usage: wallev EVENTS "BOUNCE TOKENS" [CHECKFILE]; starts "1 .0 1" (1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE), "1 .0 1 .00 1" (the table above)
// "UNKNOWN wall 1" is a halt. Checkpoints go to $LR_CKPT if set (longrun).
#include <bits/stdc++.h>
using namespace std;
#ifndef W
#define W 4
#endif
struct I{ uint64_t a[W];
  I(long long x=0){ a[0]=x; for(int i=1;i<W;i++)a[i]=x<0?~0ull:0; }
  I& operator+=(const I&o){ unsigned long long c=0; for(int i=0;i<W;i++) a[i]=__builtin_addcll(a[i],o.a[i],c,&c); return *this; }
  I& operator-=(const I&o){ unsigned long long c=0; for(int i=0;i<W;i++) a[i]=__builtin_subcll(a[i],o.a[i],c,&c); return *this; }
  bool neg()const{ return a[W-1]>>63; }
  bool zero()const{ for(int i=0;i<W;i++) if(a[i]) return false; return true; }
  void half(){ for(int i=0;i<W;i++) a[i]=(a[i]>>1)|(i+1<W? a[i+1]<<63:(a[i]&(1ull<<63))); }
  bool odd()const{ return a[0]&1; }
};
static inline I operator+(I x,const I&y){x+=y;return x;} static inline I operator-(I x,const I&y){x-=y;return x;}
static inline bool operator<(const I&x,const I&y){ if((int64_t)x.a[W-1]!=(int64_t)y.a[W-1]) return (int64_t)x.a[W-1]<(int64_t)y.a[W-1]; for(int i=W-2;i>=0;i--) if(x.a[i]!=y.a[i]) return x.a[i]<y.a[i]; return false; }
static long double ld(const I&x){ long double r=0; for(int i=W-1;i>=0;i--) r=r*18446744073709551616.0L+x.a[i]; return r; }
static string str(I x){ if(x.neg()) return "-"+str(I(0)-x); string r; while(!x.zero()){ unsigned __int128 c=0; for(int i=W-1;i>=0;i--){ c=(c<<64)|x.a[i]; x.a[i]=(uint64_t)(c/10); c%=10; } r+=char('0'+(int)c);} if(r.empty())r="0"; reverse(r.begin(),r.end()); return r; }
static string hex(const I&x){ string r=x.neg()?"":"x"; if(x.neg()) return "-"+hex(I(0)-x); char b[20]; bool on=false; for(int i=W-1;i>=0;i--) if(on||x.a[i]||!i){ snprintf(b,20,on?"%016llx":"%llx",(unsigned long long)x.a[i]); on=true; r+=b; } return r; }
static I parse(const string&s){ I r; if(s[0]=='x'){ for(size_t i=1;i<s.size();i++){ for(int j=W-1;j>=0;j--) r.a[j]=(r.a[j]<<4)|(j?r.a[j-1]>>60:0); char c=s[i]; r.a[0]|=c<='9'?c-'0':c-'a'+10; } return r; } for(char c:s){ I t=r; t+=t; I u=t; u+=u; u+=u; r=t+u+I(c-'0'); } return r; }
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
static string ck; static void put(const string&n,const string&x){ string p=ck+"/"+n; FILE*f=fopen((p+".tmp").c_str(),"w"); fwrite(x.data(),1,x.size(),f); fclose(f); rename((p+".tmp").c_str(),p.c_str()); }
static string prog(){ char b[200]; snprintf(b,200,"events %.4e sweeps 10^%.2f walls %zu",(double)ev,(double)log10l(ld(nb)),st.size()); string r=b; for(auto&e:cnt) r+="; "+e.first+": "+to_string(e.second); return r; }
static void save(){ HX=true; string s=to_string(ev)+" "+hex(nb)+" "+dump()+"\n"; HX=false; for(auto&e:cnt) s+=e.first+"="+to_string(e.second)+"\n"; put("PROGRESS",prog()); put("state.txt",s); }
int main(int c,char**v){ // ev EVENTS "START" [CHKFILE]    START: bounce, then tokens
  INF.a[W-1]=1ull<<62; P.reserve(1<<16); P.emplace_back(); P[0].sz=0;P[0].l=P[0].r=0; P[0].mn[0]=P[0].mn[1]=INF;
  unsigned long long NE=strtod(v[1],0); string start=v[2]; if(getenv("LR_CKPT")){ ck=getenv("LR_CKPT"); ifstream f(ck+"/state.txt"); string l; if(getline(f,l)){ size_t p=l.find(' '); ev=stoull(l.substr(0,p)); start=l.substr(p+1); while(getline(f,l)){ p=l.find('='); cnt[l.substr(0,p)]=stoull(l.substr(p+1)); } fprintf(stderr,"resumed at event %llu\n",ev); } } time_t lastck=time(0);
  { istringstream f(start); string x; f>>x; nb=parse(x); f>>x; vector<I> cur; string wall=""; vector<F> fs; bool first=true; vector<vector<I>> g(1); vector<string> ws;
    while(f>>x){ if(x[0]=='.'){ if(x!=".0"){ ws.push_back(x.substr(1)); g.emplace_back(); } } else g.back().push_back(parse(x)); }
    for(size_t j=0;j<g[0].size();j++) A=mg(A,mk(g[0][j])); gs=popback(A);
    for(size_t j=ws.size();j-->0;){ F e; e.w=ws[j]; e.g=g[j+1][0]; e.t=0; for(size_t q=1;q<g[j+1].size();q++) e.t=mg(e.t,mk(g[j+1][q])); st.push_back(e);} }
  map<string,string> chk; if(c>3){ ifstream f(v[3]); string l; while(getline(f,l)){ auto p=l.find(':'); istringstream s(l); string a,b; s>>a>>b; chk[b]=l.substr(p+2);} } unsigned long long okc=0;
  time_t t0=time(0),tl=t0; I one(1);
  I nextchk; vector<I> cl; for(auto&e:chk) cl.push_back(parse(e.first)); sort(cl.begin(),cl.end()); size_t ci=0; while(ci<cl.size()&&!(nb<cl[ci]))ci++;
  for(;ev<NE;ev++){
    if(ck.size()&&!(ev&0xffff)&&time(0)-lastck>=240){ save(); lastck=time(0); }
    if((nb.neg())||(nb.a[W-1]>>56)){ printf("integer range used up\n"); break; }
    // number of separators = size of A (gaps g0..g_{s-1}); make it odd
    if(!(P[A].sz&1)){ if(A){ int a,b; sp(A,1,a,b); app(a,one,I(0)); A=mg(mk(I(-1)),mg(a,b)); } else { gs+=one; A=mk(I(-1)); } }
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
  if(ck.size()){ save(); HX=false; put("RESULT",prog()+"\n"+(st.size()?"first wall "+st.back().w:"no wall")+"\nsweeps "+str(nb)+"\n"+dump(3).substr(0,4000)+"\n"); }
  printf("events %llu bounce %s (10^%.2Lf) checked %llu walls %zu time %ld\n",ev,str(nb).c_str(),log10l(ld(nb)),okc,st.size(),(long)(time(0)-t0)); for(auto&e:cnt) printf("  %s: %llu\n",e.first.c_str(),e.second);
  if(getenv("DUMP")) printf("STATE %s %s\n",str(nb).c_str(),dump().c_str());
}
