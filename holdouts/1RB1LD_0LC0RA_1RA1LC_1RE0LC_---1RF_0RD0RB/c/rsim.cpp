// Run-level simulator of 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB with jumps over repeated blocks.
//
// The tape is a list of runs of 1s separated by single 0s; a run of length 0 (".") stands for "00".
// Left of the head: stack L of blocks (pattern, count). Right of the head: stack R. The head carries
// (st, p, e): st = B or F, p = ones directly left of the head that are not yet closed by a 0,
// e = 1 when the first 1 of the next run on R has already been used.
//
// Usage: rsim <ticks> [dumpfile [tick ...]]      INIT=<file> starts from the run list in <file> (as dumped by T), head at the right end
//   stdout: one line per start and end of a stretch whose boundary word repeats with period 22 or 27
//   dumpfile: the block list at every stretch start (S) and end (E), and the plain run list at the given ticks (T)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
using namespace std;
typedef vector<int> Pat;
struct Item { int pat; long cnt; };
static unsigned long long S=0; static vector<long> pcost;
static vector<Pat> pats; static vector<char> hasdot; static map<Pat,int> patid; static vector<int> single_id_cache;
static int intern(const Pat& p){ auto it=patid.find(p); if(it!=patid.end()) return it->second; int id=pats.size(); pats.push_back(p); { long c=0; for(int x:p) c+=x+3; pcost.push_back(c);} bool d=false; for(int x:p) if(x==0) d=true; hasdot.push_back(d); patid[p]=id; return id; }
static int single_id(int r){ if(r<(int)single_id_cache.size() && single_id_cache[r]>=0) return single_id_cache[r]; int id=intern(Pat{r}); if(r>=(int)single_id_cache.size()) single_id_cache.resize(r+1,-1); single_id_cache[r]=id; return id; }
struct Halt{}; struct Fail{};

static vector<Item> L, R;

static inline void pushR_item(Item it){ if(it.cnt<=0) return; if(!R.empty() && R.back().pat==it.pat) R.back().cnt+=it.cnt; else R.push_back(it); }
static inline void pushR_run(int r){ pushR_item(Item{single_id(r),1}); }
static int popR(){
  Item &t=R.back(); int pid=t.pat; int n=pats[pid].size(); int r=pats[pid][0];
  if(--t.cnt==0) R.pop_back();
  for(int i=n-1;i>=1;i--) pushR_run(pats[pid][i]);
  return r; }
static int peekR(long i){
  for(int k=(int)R.size()-1;k>=0;k--){ const Pat&P=pats[R[k].pat]; long n=(long)P.size()*R[k].cnt; if(i<n) return P[i%P.size()]; i-=n; }
  return 0; }
static void pushL_item(Item it){ if(it.cnt<=0) return; if(!L.empty() && L.back().pat==it.pat) L.back().cnt+=it.cnt; else L.push_back(it); }
static int tail_singles(int maxn, int *buf){ int n=0; static int tmp[64];
  for(int k=(int)L.size()-1;k>=0 && n<maxn;k--){ const Pat&P=pats[L[k].pat]; if(P.size()!=1) break; long c=L[k].cnt; for(long j=0;j<c && n<maxn;j++) tmp[n++]=P[0]; }
  for(int i=0;i<n;i++) buf[i]=tmp[n-1-i];
  return n; }
static void drop_singles(long n){ while(n>0){ Item&t=L.back(); if(t.cnt<=n){ n-=t.cnt; L.pop_back(); } else { t.cnt-=n; n=0; } } }
static void emit(int r){
  pushL_item(Item{single_id(r),1});
  int k=(int)L.size()-1; int n=0;
  while(k>=0 && pats[L[k].pat].size()==1 && n<=16){ n+=L[k].cnt>16?17:(int)L[k].cnt; k--; }
  if(k>=0 && n<=16){ const Pat&W=pats[L[k].pat]; if((int)W.size()==n){ int buf[16]; tail_singles(n,buf); bool ok=true; for(int i=0;i<n;i++) if(buf[i]!=W[i]){ok=false;break;} if(ok){ drop_singles(n); L.back().cnt++; return; } } }
  int buf[12]; int m=tail_singles(12,buf);
  for(int len=2;len<=6;len++){ if(m<2*len) break; const int*a=buf+m-2*len; bool ok=true; for(int i=0;i<len;i++) if(a[i]!=a[i+len]){ok=false;break;} if(!ok) continue;
    bool prim=true; for(int d=1;d<len;d++) if(len%d==0){ bool rep=true; for(int i=0;i<len;i++) if(a[i]!=a[i%d]){rep=false;break;} if(rep) prim=false; } if(!prim) continue;
    Pat X(a,a+len); drop_singles(2*len); pushL_item(Item{intern(X),2}); return; }
}
static void pushL_block(const Pat& W, long m){
  if(W.size()==1){ pushL_item(Item{single_id(W[0]),m}); return; }
  int n=W.size(); int buf[16]; int have=tail_singles(n-1<16?n-1:16,buf); int best=0;
  for(int t=have;t>=1;t--){ bool ok=true; for(int i=0;i<t;i++) if(buf[have-t+i]!=W[n-t+i]){ok=false;break;} if(ok){best=t;break;} }
  if(best==0){ pushL_item(Item{intern(W),m}); return; }
  Pat W2(n); for(int i=0;i<best;i++) W2[i]=W[n-best+i]; for(int i=best;i<n;i++) W2[i]=W[i-best];
  drop_singles(best); pushL_item(Item{intern(W2),m}); for(int i=0;i<best;i++) pushL_item(Item{single_id(W[n-best+i]),1});
}
static int popL_run(){ if(L.empty()) return 0; Item&t=L.back(); int pid=t.pat; int n=pats[pid].size(); int r=pats[pid][n-1];
  if(--t.cnt==0) L.pop_back();
  for(int i=0;i<n-1;i++) pushL_item(Item{single_id(pats[pid][i]),1});
  return r; }

// ---------- memo of block jumps ----------
struct Jump { int t; Pat W; long cost; };
static map<vector<int>,Jump> memo;
struct VT { vector<int> Lv; const Pat*P; long pos; long limit; long cost; };
static void vstep(VT&v,int&st,int&p,int&e){
  auto peek=[&](int i)->int{ long q=v.pos+i; if(q>=v.limit) throw Fail(); return (*v.P)[q%v.P->size()]; };
  if(v.pos>=v.limit) throw Fail();
  int k=(*v.P)[v.pos% v.P->size()]-e; v.pos++; e=0;
  for(;;){
    if(st==0){
      while(k>=3){ v.Lv.push_back(p+2); p=0; k-=3; v.cost+=5; }
      if(k==0){ if(p==0){ if(v.Lv.empty()) throw Fail(); int l=v.Lv.back(); v.Lv.pop_back(); p=l+2; v.cost+=3; return; } throw Fail(); }
      if(k==1){ v.Lv.push_back(p); p=1; v.cost+=2; return; }
      { int r1=peek(0); if(r1>=1){ p+=4; e=1; v.cost+=8; return; } int r2=peek(1); if(r2>=1){ v.Lv.push_back(p+2); p=2; v.pos++; st=1; e=1; v.cost+=7; return; } throw Fail(); }
    } else {
      if(k>=1){ v.Lv.push_back(p); p=0; k--; st=0; v.cost+=1; continue; }
      int r1=peek(0); if(r1>=1){ p+=2; e=1; st=0; v.cost+=4; return; } int r2=peek(1); if(r2>=1){ v.Lv.push_back(p); p=2; v.pos++; e=1; st=1; v.cost+=3; return; } throw Fail();
    }
  }
}
static const Jump& find_jump(int st,int p,int e,int pid){
  vector<int> key{st,p,e,pid}; auto it=memo.find(key); if(it!=memo.end()) return it->second;
  Jump J; J.t=0; const Pat&P=pats[pid]; int n=P.size(); int T= n==1?12: (n<=4?6:3);
  VT v; v.P=&P; v.pos=0; v.cost=0; v.limit=(long)n*(T+3); int s=st,pp=p,ee=e;
  try{ while(v.pos<(long)n*T){ vstep(v,s,pp,ee); if(v.pos%n==0 && s==st && pp==p && ee==e){ J.t=v.pos/n; J.W=v.Lv; J.cost=v.cost; break; } } } catch(Fail&){ J.t=0; }
  if(J.t>0 && J.W.empty()) J.t=0;
  return memo[key]=J; }

// ---------- main loop ----------
static long ticks=0, njump=0, nstep=0;
static int st=0,p=0,e=0;
static vector<uint64_t> sigs;
static FILE* dumpf=0; static vector<long> dumpticks; static size_t dumpi=0;
static void dump_blocks(long tick, const char* tag){ if(!dumpf) return; fprintf(dumpf,"%s %ld",tag,tick); for(auto&it:L){ const Pat&P=pats[it.pat]; fputc(' ',dumpf); if(P.size()>1) fputc('(',dumpf); for(size_t i=0;i<P.size();i++){ if(i) fputc(',',dumpf); if(P[i]) fprintf(dumpf,"%d",P[i]); else fputc('.',dumpf);} if(P.size()>1) fputc(')',dumpf); if(it.cnt!=1) fprintf(dumpf,"^%ld",it.cnt); } fputc('\n',dumpf); fflush(dumpf); }
static void dump_plain(long tick, bool dot){ if(!dumpf) return; fprintf(dumpf,"T %ld %llu",tick,S); for(auto&it:L){ const Pat&P=pats[it.pat]; for(long c=0;c<it.cnt;c++) for(int x:P){ if(x) fprintf(dumpf," %d",x); else fprintf(dumpf," ."); } } if(dot) fprintf(dumpf," ."); fputc('\n',dumpf); fflush(dumpf); }
static long trk_a=0,trk_b=0,trk_s=1;
static long per22=0, per27=0, curstart=0; static int cur=0;
static void on_tick(bool dot){
  ticks++;
  int k=(int)L.size()-1; long tl=0; while(k>=0 && pats[L[k].pat].size()==1 && pats[L[k].pat][0]==1){ tl+=L[k].cnt; k--; }
  uint64_t h=1469598103934665603ULL; int got=0; if(dot) h=(h^99)*1099511628211ULL;
  for(;k>=0 && got<8;k--){ const Pat&P=pats[L[k].pat]; long tot=L[k].cnt*(long)P.size(); for(long j=0;j<tot && got<8;j++){ int r=P[P.size()-1-(j%P.size())]; h=(h^(uint64_t)(r+7))*1099511628211ULL; got++; } }
  sigs.push_back(h);
  long i=ticks-1;
  per22 = (i>=22 && sigs[i]==sigs[i-22]) ? per22+1 : 0;
  per27 = (i>=27 && sigs[i]==sigs[i-27]) ? per27+1 : 0;
  int now = per22>=44 ? 22 : (per27>=54 ? 27 : 0);
  if(now!=cur){
    if(cur!=0){ { printf("end   tick %ld period %d length %ld step %llu word", i, cur, i-curstart, S); int kk=(int)L.size()-1; while(kk>=0 && pats[L[kk].pat].size()==1 && pats[L[kk].pat][0]==1) kk--; int w[6]; int g=0; for(;kk>=0 && g<6;kk--){ const Pat&P=pats[L[kk].pat]; long tot=L[kk].cnt*(long)P.size(); for(long j=0;j<tot && g<6;j++) w[g++]=P[P.size()-1-(j%P.size())]; } for(int j=g-1;j>=0;j--){ if(w[j]) printf(" %d",w[j]); else printf(" ."); } printf("\n"); } dump_blocks(ticks,"E"); }
    if(now!=0){ curstart=i-2*now; printf("start tick %ld period %d tail %ld blocks %zu\n", curstart, now, tl, L.size()); dump_blocks(ticks,"S"); }
    cur=now; fflush(stdout);
  }
  if(trk_b>ticks-1 && ticks-1>=trk_a && (ticks-1-trk_a)%trk_s==0){ long tot=0,last=-1; for(auto&it:L){ const Pat&P=pats[it.pat]; if(hasdot[it.pat]){ int j=P.size()-1; while(P[j]!=0) j--; last=tot+(it.cnt-1)*(long)P.size()+j; } tot+=it.cnt*(long)P.size(); } printf("trk %ld runs %ld dot %ld fromend %ld tail %ld\n",ticks-1,tot,last,tot-tl-last,tl); }
  while(dumpi<dumpticks.size() && dumpticks[dumpi]==ticks){ dump_plain(ticks,dot); dumpi++; }
}
static void do_return(){
  if(R.empty()) on_tick(false);
  S+=3;
  for(;;){
    if(L.empty()){ p=2; st=0; e=0; return; }
    Item t=L.back();
    if(!hasdot[t.pat]){ L.pop_back(); S+=(unsigned long long)t.cnt*pcost[t.pat]; pushR_item(t); continue; }
    if(pats[t.pat].size()==1){ if(--L.back().cnt==0) L.pop_back(); int a=popL_run(); p=a+2; st=0; e=0; return; }
    int pid=t.pat; if(--L.back().cnt==0) L.pop_back();
    const Pat Q=pats[pid]; int n=Q.size(); int j=n-1; while(Q[j]!=0) j--;
    for(int i=n-1;i>j;i--){ pushR_run(Q[i]); S+=Q[i]+3; }
    for(int i=0;i<j;i++) pushL_item(Item{single_id(Q[i]),1});
    int a=popL_run(); p=a+2; st=0; e=0; return;
  }
}
static void run(long maxticks){
  L.clear(); R.clear(); st=0; p=1; e=0; S=1;
  if(getenv("INIT")){ FILE*f=fopen(getenv("INIT"),"r"); char tok[64]; while(fscanf(f,"%63s",tok)==1){ if(tok[0]=='.') emit(0); else emit(atoi(tok)); } fclose(f); p=0; do_return(); }
  while(ticks<maxticks){
    if(!R.empty()){
      Item&t=R.back();
      if(t.cnt>=6){ const Jump&J=find_jump(st,p,e,t.pat); if(J.t>0){ long m=(t.cnt-2)/J.t; if(m>=1){ t.cnt-=m*J.t; S+=(unsigned long long)m*J.cost;
            const Pat&W=J.W; int n=W.size(); int d=1; for(;d<n;d++){ if(n%d) continue; bool rep=true; for(int i=0;i<n;i++) if(W[i]!=W[i%d]){rep=false;break;} if(rep) break; }
            if(d==1) pushL_item(Item{single_id(W[0]),m*n}); else { Pat X(W.begin(),W.begin()+d); pushL_block(X,m*(n/d)); }
            njump++; continue; } } }
    }
    nstep++;
    int k;
    if(R.empty()){ k=0; if(e){ fprintf(stderr,"bad e at blank\n"); exit(1);} } else k=popR()-e;
    e=0;
    for(;;){
      if(st==0){
        if(k>=3){ emit(p+2); p=0; k-=3; long q=k/3; if(q>0){ pushL_item(Item{single_id(2),q}); k-=3*q; } S+=5*(1+q); }
        if(k==0){ if(p==0){ if(R.empty()) on_tick(true); int l=popL_run(); p=l+2; S+=3; break; } emit(p); p=0; do_return(); break; }
        if(k==1){ emit(p); p=1; S+=2; break; }
        { int r1=peekR(0); if(r1>=1){ p+=4; e=1; S+=8; break; } int r2=peekR(1); if(r2>=1){ emit(p+2); p=2; popR(); st=1; e=1; S+=7; break; } throw Halt(); }
      } else {
        if(k>=1){ emit(p); p=0; k--; st=0; S+=1; continue; }
        int r1=peekR(0); if(r1>=1){ p+=2; e=1; st=0; S+=4; break; } int r2=peekR(1); if(r2>=1){ emit(p); p=2; popR(); e=1; st=1; S+=3; break; } throw Halt();
      }
    }
  }
}
int main(int c,char**v){
  long maxticks= c>1? atol(v[1]) : 20000;
  if(c>2){ dumpf=fopen(v[2],"w"); for(int i=3;i<c;i++) dumpticks.push_back(atol(v[i])); }
  if(getenv("TRACK")) sscanf(getenv("TRACK"),"%ld:%ld:%ld",&trk_a,&trk_b,&trk_s);
  try{ run(maxticks); } catch(Halt&){ printf("HALT at tick %ld step about %llu\n",ticks,S); }
  if(cur!=0) printf("cut   tick %ld period %d length %ld\n", ticks, cur, ticks-curstart);
  fprintf(stderr,"ticks %ld rawsteps %llu macro %ld jumps %ld patterns %zu memo %zu L %zu\n",ticks,S,nstep,njump,pats.size(),memo.size(),L.size());
  return 0; }
