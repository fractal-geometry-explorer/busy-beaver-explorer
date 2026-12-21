// General visit-accelerated simulator with exact big counts.  See gvis.py for the algorithm (same, in Python).
// A visit of signature (SIN, D, CTX, SOUT): the head is at q in state SIN and the D-1 cells left of it hold CTX
// (nearest first); it ends the first time the head is at q-D, in state SOUT with CTX restored.
// usage: gvis MACHINE discover [NSTEPS]
//        gvis MACHINE run SIG [MAXTOP] [MAXSEC]        SIG = e.g. C20A  (state, D, ctx bits, exit state)
//        gvis MACHINE validate SIG R NSTEPS
// A leading "m:" on MACHINE mirrors the table (left and right exchanged).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <ctime>
#include <vector>
#include <string>
#include <unordered_map>
#include <algorithm>
using namespace std;
typedef vector<uint32_t> Big;   // little endian, no leading zeros; empty = 0
static bool isz(const Big&a){ return a.empty(); }
static void trim(Big&a){ while(!a.empty()&&a.back()==0) a.pop_back(); }
static Big bsmall(uint64_t v){ Big a; while(v){ a.push_back((uint32_t)v); v>>=32;} return a; }
static uint32_t divmod(Big&a,uint32_t d){ uint64_t r=0; for(int i=(int)a.size()-1;i>=0;i--){ uint64_t c=(r<<32)|a[i]; a[i]=(uint32_t)(c/d); r=c%d; } trim(a); return (uint32_t)r; }
static void muladd(Big&a,uint32_t m,uint32_t add){ uint64_t c=add; for(size_t i=0;i<a.size();i++){ c+= (uint64_t)a[i]*m; a[i]=(uint32_t)c; c>>=32; } while(c){ a.push_back((uint32_t)c); c>>=32; } trim(a); }
static void dec(Big&a){ for(size_t i=0;i<a.size();i++){ if(a[i]--) break; } trim(a); }
static long bits(const Big&a){ if(a.empty()) return 0; long b=(a.size()-1)*32; uint32_t t=a.back(); while(t){ b++; t>>=1; } return b; }
static bool gt(const Big&a,uint32_t v){ return a.size()>1 || (a.size()==1 && a[0]>v); }

static int tmw[6][2], tmd[6][2], tms[6][2];
#define TSZ (1L<<30)
static uint8_t *tape; static long lo=0, hi=0;
static uint64_t thash=0;
static inline uint64_t zob(long p){ uint64_t x=(uint64_t)p*0x9E3779B97F4A7C15ULL; x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; x^=x>>32; return x; }
static inline void wr(long p,int v){ if(tape[p]!=v){ tape[p]=v; thash^=zob(p);} if(p>=hi) hi=p+1; if(p<lo) lo=p; }
static int SIN=2, SOUT=0, D=2, CTX=0, HEADC=-1;
static long topvis=0, nsingle=0, nraw=0, rawsteps=0, nbatch=0, ncyc=0, maxbits=0, maxtop=0, maxsec=0, maxraw=20000000;
static int depth=0, maxdepth=0;
static time_t t0;
#define MAXW 14
struct Rule { uint16_t out; uint8_t k; };
static unordered_map<uint32_t,Rule> rules; static bool haveW[MAXW+1];
struct Cyc { int stamp; bool ok; int W, L; uint8_t k[8]; uint16_t fin[8]; };
static unordered_map<uint32_t,Cyc> cycs;
static vector<pair<long,uint64_t>> recs; static long recmax=0;
static void report(const char*why){
  printf("%s topvis %ld lo %ld hi %ld singles %ld raws %ld rawsteps %ld batches %ld compressed %ld rules %zu maxbits %ld maxdepth %d t %lds\n",
    why,topvis,lo,hi,nsingle,nraw,rawsteps,nbatch,ncyc,rules.size(),maxbits,maxdepth,(long)(time(0)-t0)); fflush(stdout);
}
struct Stop{}; 
static void die(const char*why){ report(why); throw Stop(); }
static inline bool isentry(long pos){ if(HEADC>=0 && tape[pos]!=HEADC) return false; for(int i=0;i<D-1;i++) if(tape[pos-1-i]!=((CTX>>i)&1)) return false; return true; }
static inline int win(long p,int w){ int b=0; for(int i=0;i<w;i++) b|=tape[p+i]<<i; return b; }
static inline void setwin(long p,int w,int b){ for(int i=0;i<w;i++) wr(p+i,(b>>i)&1); }
static void batch(long p, Big n);
static bool halted=false;
static void raw(long p,bool top){
  long pos=p, tmax= top? p-1 : p, q=-1, n=0; int st= top?0:SIN, nsub=0; bool reg=true; int init=0, seen=0;
  nraw++;
  for(;;){
    if(st==SIN && (top||pos>tmax) && isentry(pos)){
      if(top){ topvis++; if(recmax && (long)recs.size()<recmax) recs.push_back({pos,thash});
        if((maxtop && topvis>maxtop) || (recmax && (long)recs.size()>=recmax)) die("DONE");
        if(maxsec && (topvis&63)==0 && time(0)-t0>maxsec) die("TIME"); }
      if(nsub==0) q=pos; else if(q!=pos) reg=false;
      nsub++; batch(pos,bsmall(1)); pos-=D; st=SOUT;
      if(!top && pos<=p-D) die("ANOM sub returned outside");
      continue;
    }
    int c=tape[pos];
    if(pos>tmax) tmax=pos;
    if(!top){ long o=pos-p; if(o>=0&&o<MAXW&&!((seen>>o)&1)){ seen|=1<<o; init|=c<<o; } }
    if(tmw[st][c]<0){ halted=true; printf("HALT state %c reading %d at pos %ld top visit %ld depth %d\n",'A'+st,c,pos,topvis,depth); die("HALT"); }
    wr(pos,tmw[st][c]); pos+=tmd[st][c]; st=tms[st][c]; n++; rawsteps++;
    if(pos<=-TSZ/2+64||pos>=TSZ/2-64) die("ANOM tape overflow");
    if(!top && n>maxraw) die("ANOM raw visit too long");
    if((rawsteps&0xFFFFF)==0 && maxsec && time(0)-t0>maxsec) die("TIME");
    if(!top && pos==p-D){ int hc=HEADC; HEADC=-1; bool okr=isentry(p); HEADC=hc; if(st!=SOUT||!okr) die("ANOM bad return"); break; }
  }
  long w;
  if(nsub){ if(!reg||tmax>=q) return; w=q-p; } else w=tmax+1-p;
  if(w>MAXW||w<1||nsub>255) return;
  if((seen&((1<<w)-1))!=(1<<w)-1) return;
  uint32_t key=(w<<16)|(init&((1<<w)-1));
  if(!rules.count(key)){ rules[key]={(uint16_t)win(p,w),(uint8_t)nsub}; haveW[w]=true; }
}
static bool match(int buf,int&w,Rule&r){ for(int i=1;i<=MAXW;i++) if(haveW[i]){ auto it=rules.find((i<<16)|(buf&((1<<i)-1))); if(it!=rules.end()){ w=i; r=it->second; return true; } } return false; }
static Cyc* findcycle(long p){
  int b0=win(p,MAXW); Cyc&cy=cycs[b0];
  if(cy.stamp==(int)rules.size()+1) return cy.ok?&cy:nullptr;
  cy.stamp=rules.size()+1; cy.ok=false;
  int buf=b0, ws[8], ks[8], bs[8];
  for(int L=1;L<=8;L++){
    int w; Rule r; if(!match(buf,w,r)) break;
    buf=(buf&~((1<<w)-1))|r.out; ws[L-1]=w; ks[L-1]=r.k; bs[L-1]=buf;
    int sw=0,W=0; bool bad=false;
    for(int i=0;i<L;i++){ if(ks[i]>0){ if(sw&&sw!=ws[i]) bad=true; sw=ws[i]; } if(ws[i]>W) W=ws[i]; }
    if(bad) break;
    if(sw&&W>sw) continue;
    if((buf&((1<<W)-1))==(b0&((1<<W)-1))){ cy.ok=true; cy.W=W; cy.L=L; for(int i=0;i<L;i++){ cy.k[i]=ks[i]; cy.fin[i]=bs[i]&((1<<W)-1);} break; }
  }
  return cy.ok?&cy:nullptr;
}
static void batch(long p, Big n){
  if(++depth>maxdepth) maxdepth=depth;
  while(!isz(n)){
    nbatch++;
    long b=bits(n); if(b>maxbits) maxbits=b;
    if(p+2*MAXW>=TSZ/2) die("ANOM tape overflow");
    Cyc*cy=findcycle(p);
    if(cy){
      int L=cy->L, M=0; for(int i=0;i<L;i++) M+=cy->k[i];
      if(gt(n,L)) ncyc++;
      uint32_t rem=divmod(n,L); int part=0; for(uint32_t i=0;i<rem;i++) part+=cy->k[i];
      muladd(n,M,part);
      setwin(p,cy->W, rem? cy->fin[rem-1] : cy->fin[L-1]);
      p+=cy->W; continue;
    }
    nsingle++;
    int w; Rule r;
    if(match(win(p,MAXW),w,r)){ setwin(p,w,r.out); if(r.k) batch(p+w,bsmall(r.k)); }
    else raw(p,false);
    dec(n);
  }
  depth--;
}
static void load(const char*s0){
  string s=s0; bool mir=false; if(s.rfind("m:",0)==0){ mir=true; s=s.substr(2); }
  for(int q=0;q<6;q++) for(int c=0;c<2;c++){ const char*t=s.c_str()+q*7+c*3;
    if(t[0]=='-') tmw[q][c]=-1; else { tmw[q][c]=t[0]-'0'; tmd[q][c]=(t[1]=='R')!=mir?1:-1; tms[q][c]=t[2]-'A'; } }
}
static void setsig(const char*g){ SIN=g[0]-'A'; D=g[1]-'0'; CTX=0; for(int i=0;i<D-1;i++) CTX|=(g[2+i]-'0')<<i; SOUT=g[1+D]-'A'; if(g[2+D]=='/') HEADC=g[3+D]-'0'; }
static void discover(long nsteps){
  struct Cand{ int sin,d,ctx,sout; long n,nest; bool bad; vector<long> open; int hc; };
  vector<Cand> cs;
  for(int d=1;d<=4;d++) for(int s=0;s<6;s++) for(int cb=0;cb<(1<<(d-1));cb++) for(int hc=-1;hc<=1;hc++) cs.push_back({s,d,cb,-1,0,0,false,{},hc});
  long pos=0; int st=0;
  for(long n=0;n<nsteps;n++){
    for(auto&c:cs){ if(c.bad) continue;
      while(!c.open.empty() && pos<=c.open.back()-c.d){ long q=c.open.back(); c.open.pop_back();
        if(pos!=q-c.d){ c.bad=true; break; }
        if(c.sout<0) c.sout=st;
        bool ok=(c.sout==st); for(int i=0;i<c.d-1;i++) if(tape[q-1-i]!=((c.ctx>>i)&1)) ok=false;
        if(!ok){ c.bad=true; break; } c.n++; }
      if(c.bad) continue;
      if(st==c.sin){ bool e=(c.hc<0||tape[pos]==c.hc); for(int i=0;i<c.d-1;i++) if(tape[pos-1-i]!=((c.ctx>>i)&1)) e=false;
        if(e && !(c.open.size() && c.open.back()==pos)){ if(c.open.size()) c.nest++; c.open.push_back(pos); } }
    }
    int cc=tape[pos]; if(tmw[st][cc]<0) break; tape[pos]=tmw[st][cc]; pos+=tmd[st][cc]; st=tms[st][cc];
  }
  sort(cs.begin(),cs.end(),[](const Cand&a,const Cand&b){ return a.n>b.n; });
  for(auto&c:cs) if(!c.bad && c.n>=20 && c.nest>=10){ printf("%c%d",'A'+c.sin,c.d); for(int i=0;i<c.d-1;i++) printf("%d",(c.ctx>>i)&1); printf("%c",'A'+c.sout); if(c.hc>=0) printf("/%d",c.hc); printf(" %ld %ld\n",c.n,c.nest); }
}
int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage\n"); return 2; }
  load(argv[1]); uint8_t*t0p=(uint8_t*)calloc(TSZ,1); tape=t0p+TSZ/2; t0=time(0);
  string cmd=argv[2];
  if(cmd=="discover"){ discover(argc>3?atol(argv[3]):300000); return 0; }
  setsig(argv[3]);
  if(cmd=="run"){ if(argc>4) maxtop=atol(argv[4]); if(argc>5) maxsec=atol(argv[5]);
    try{ raw(0,true); }catch(Stop&){} return halted?10:0; }
  if(cmd=="validate"){ recmax=atol(argv[4]); long nsteps=atol(argv[5]); maxsec=argc>6?atol(argv[6]):20;
    try{ raw(0,true); }catch(Stop&){}
    // direct run
    memset(t0p,0,TSZ); thash=0; long pos=0; int st=0; size_t i=0;
    for(long n=0;n<nsteps && i<recs.size();n++){
      if(st==SIN && pos==recs[i].first && thash==recs[i].second) i++;
      int c=tape[pos]; if(tmw[st][c]<0) break; if(tape[pos]!=tmw[st][c]){ tape[pos]=tmw[st][c]; thash^=zob(pos);} pos+=tmd[st][c]; st=tms[st][c]; }
    printf("VALID %zu of %zu\n",i,recs.size()); return 0; }
  return 2;
}
