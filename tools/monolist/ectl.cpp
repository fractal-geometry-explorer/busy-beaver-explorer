// ectl: closed-set search (as tools/c/dfa_ctl.cpp: exact window of 2K+1 cells, one automaton state per side) whose
// side automata have fixed state semantics: (last k cells, number of cells since the last marker word, mod M; or
// "no marker yet"). Edges are first learned from the run (every P steps up to Tlearn, both sides read from the far
// end towards the head); then the closure is computed from the configuration at step Tseed, and every edge the
// closure needs is added (a least fixed point, restarted after each batch). The languages only grow, so the result
// is sound: CLOSED with no halt means the machine never halts. Prints "HALT reachable" with the abstract path when
// the abstraction is too coarse.
// usage: ectl MACHINE K k M Tlearn P Tseed [MARKERS]   (MARKERS: comma-separated bit words, default 000,111)
// Built for the monotone-list lead (holdouts/recent-proofs/followup/monotone-list.md); closes none of its 6 machines.
#include <bits/stdc++.h>
using namespace std;
int NS_[6][2],WR[6][2],MV[6][2];
int k,M,NST;
vector<pair<int,int>> MK; // (pattern bits, length)
int stepst(int s,int c){ int suf=s/(M+1), cnt=s%(M+1); int x=(suf<<1)|c; int nsuf=x&((1<<k)-1); bool hit=false;
  for(auto [p,l]:MK) if((x&((1<<l)-1))==p) hit=true; int nc;
  if(hit) nc=0; else nc= cnt==M?M:(cnt+1)%M; return nsuf*(M+1)+nc; }
struct Side{ vector<char> has[2]; vector<char> reach; vector<vector<pair<int,int>>> pre; int start;
  void init(){has[0].assign(NST,0);has[1].assign(NST,0);start=0;}
  void build(){ reach.assign(NST,0); reach[start]=1; vector<int> st{start};
    while(!st.empty()){int s=st.back();st.pop_back(); for(int c=0;c<2;c++) if(has[c][s]){int t=stepst(s,c); if(!reach[t]){reach[t]=1;st.push_back(t);}}}
    pre.assign(NST,{}); for(int s=0;s<NST;s++) if(reach[s]) for(int c=0;c<2;c++) if(has[c][s]) pre[stepst(s,c)].push_back({s,c}); }
  int nreach(){int n=0;for(char x:reach)n+=x;return n;}
};
int main(int argc,char**argv){
  const char*m=argv[1]; int K=atoi(argv[2]); k=atoi(argv[3]); M=atoi(argv[4]); long long TL=atoll(argv[5]),P=atoll(argv[6]),TS=atoll(argv[7]); int maxit=1000; { string ms=argc>8?argv[8]:"000,111"; stringstream ss(ms); string tok; while(getline(ss,tok,',')){int p=0; for(char ch:tok)p=p*2+(ch-'0'); MK.push_back({p,(int)tok.size()});} }
  for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*p=m+q*7+y*3; if(p[0]=='-'){NS_[q][y]=-1;continue;} WR[q][y]=p[0]-'0';MV[q][y]=p[1]=='R'?1:-1;NS_[q][y]=p[2]-'A';}
  NST=(1<<k)*(M+1); Side L,R; L.init();R.init();
  int W=2*K+1;
  // learn + seed
  int SZ=1<<25; vector<uint8_t> t(SZ,0); long long h=SZ/2,lo=h,hi=h; int q=0; long long TT=max(TL,TS);
  uint64_t seedw=0; int seedq=0; long long seedh=0,seedlo=0,seedhi=0; vector<uint8_t> seedtape;
  for(long long i=0;i<=TT;i++){
    if(i<=TL && i%P==0){ int s=L.start; for(long long x=lo-3;x<h;x++){int c=t[x]; L.has[c][s]=1; s=stepst(s,c);} s=R.start; for(long long x=hi+3;x>h;x--){int c=t[x]; R.has[c][s]=1; s=stepst(s,c);} }
    if(i==TS){ seedq=q; seedh=h; seedlo=lo; seedhi=hi; }
    if(i==TT) break;
    int y=t[h]; int ns=NS_[q][y]; if(ns<0){printf("halts at %lld\n",i);return 1;} t[h]=WR[q][y]; h+=MV[q][y]; q=ns; lo=min(lo,h); hi=max(hi,h);
  }
  // re-simulate to seed (simple: rerun to TS)
  { vector<uint8_t> t2(SZ,0); long long h2=SZ/2,lo2=h2,hi2=h2; int q2=0;
    for(long long i=0;i<TS;i++){int y=t2[h2];int ns=NS_[q2][y]; t2[h2]=WR[q2][y]; h2+=MV[q2][y]; q2=ns; lo2=min(lo2,h2); hi2=max(hi2,h2);}
    seedtape=t2; seedq=q2; seedh=h2; seedlo=lo2; seedhi=hi2; }
  int it;
  for(it=0;it<maxit;it++){
    L.build(); R.build();
    // seed
    int sl=L.start; for(long long x=seedlo-3;x<seedh-K;x++){int c=seedtape[x]; if(!L.has[c][sl]){L.has[c][sl]=1;} sl=stepst(sl,c);} 
    int sr=R.start; for(long long x=seedhi+3;x>seedh+K;x--){int c=seedtape[x]; if(!R.has[c][sr]){R.has[c][sr]=1;} sr=stepst(sr,c);} 
    L.build(); R.build();
    uint64_t w=0; for(int j=0;j<W;j++) w|=(uint64_t)seedtape[seedh-K+j]<<j;
    // BFS
    struct C{uint8_t q;uint64_t w;int sl,sr;};
    auto key=[&](const C&c){return make_tuple(c.q,c.w,c.sl,c.sr);};
    set<tuple<uint8_t,uint64_t,int,int>> seen; map<tuple<uint8_t,uint64_t,int,int>,tuple<uint8_t,uint64_t,int,int>> par;
    deque<C> Q; C c0{(uint8_t)seedq,w,sl,sr}; Q.push_back(c0); seen.insert(key(c0));
    int added=0; bool halt=false; C hc;
    while(!Q.empty()){ C c=Q.front();Q.pop_front();
      int y=(c.w>>K)&1; int ns=NS_[c.q][y]; if(ns<0){halt=true;hc=c;break;}
      uint64_t w2=(c.w&~(1ULL<<K))|((uint64_t)WR[c.q][y]<<K);
      vector<C> nx;
      if(MV[c.q][y]>0){ int cc=w2&1; if(!L.has[cc][c.sl]){L.has[cc][c.sl]=1;added++;continue;} int a=stepst(c.sl,cc);
        for(auto [st,cb]:R.pre[c.sr]) nx.push_back(C{(uint8_t)ns,(w2>>1)|((uint64_t)cb<<(W-1)),a,st}); }
      else { int cc=(w2>>(W-1))&1; if(!R.has[cc][c.sr]){R.has[cc][c.sr]=1;added++;continue;} int a=stepst(c.sr,cc);
        for(auto [st,cb]:L.pre[c.sl]) nx.push_back(C{(uint8_t)ns,((w2<<1)&((1ULL<<W)-1))|(uint64_t)cb,st,a}); }
      for(auto&n:nx){auto kk=key(n); if(!seen.count(kk)){seen.insert(kk);par[kk]=key(c);Q.push_back(n);}}
      if(seen.size()>50000000){printf("LIMIT\n");return 3;}
    }
    printf("iter %d: configs %zu, added %d edges, L states %d, R states %d\n",it,seen.size(),added,L.nreach(),R.nreach()); fflush(stdout);
    if(halt){ printf("HALT reachable\n"); auto kk=key(hc); int n=0; while(par.count(kk)&&n<40){ auto [qq,ww,a,b]=kk; printf("  %c [",'A'+qq); for(int j=0;j<W;j++){if(j==K)putchar('<');putchar('0'+((ww>>j)&1));if(j==K)putchar('>');} printf("] sL=%d/%d sR=%d/%d\n",a/(M+1),a%(M+1),b/(M+1),b%(M+1)); kk=par[kk]; n++;} return 1; }
    if(added==0){ printf("CLOSED: result NONHALT\n"); return 0; }
  }
  printf("no convergence\n"); return 4;
}
