// Weighted closed-tape-language decider (WFAR-style), own formulation.
// Left WDFA reads the left part from the far (blank) end toward the head, right WDFA reads the right part
// from its far end toward the head. Each transition carries an integer weight. An abstract state is
// t=(qL, s, b, qR); its value is a 2-D octagon over (X,Y) = (left weight, right weight).
// C = { configs : (X,Y) in V(t) }. Closure is checked with the predecessor rule of FAR plus the static
// range constraint X in rngL(qL), Y in rngR(qR) (min/max weight of any word reaching that state).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const ll INF = (ll)4e18;
static inline ll sadd(ll a, ll b){ if(a>=INF||b>=INF) return INF; if(a<=-INF||b<=-INF) return -INF; return a+b; }

struct TM { int nxt[6][2], wr[6][2], mv[6][2]; bool def[6][2]; int ns; };
TM parse(const string&s){ TM t; t.ns=0; int i=0; for(int q=0;q<6;q++){ for(int b=0;b<2;b++){ string tr=s.substr(i,3); i+=3;
   if(tr[0]=='-'||tr[2]=='H'||tr[2]=='Z'){t.def[q][b]=false;} else {t.def[q][b]=true; t.wr[q][b]=tr[0]-'0'; t.mv[q][b]=tr[1]=='R'?1:-1; t.nxt[q][b]=tr[2]-'A';}}
   i++; t.ns++; if(i>=(int)s.size()) break;} return t; }

struct WDFA { int n; int to[4][2]; int w[4][2]; ll rlo[4], rhi[4]; vector<pair<int,int>> pred[4]; /* (p,c) */ };
// Octagon in 2-D: forms 0:X 1:Y 2:X+Y 3:X-Y
struct Oct { ll lo[4], hi[4]; bool empty; };
static Oct full(){ Oct o; for(int i=0;i<4;i++){o.lo[i]=-INF;o.hi[i]=INF;} o.empty=false; return o; }
static ll fdiv(ll a){ // floor(a/2)
  if(a>=INF||a<=-INF) return a; return a>=0? a/2 : -((-a+1)/2); }
static ll cdiv(ll a){ if(a>=INF||a<=-INF) return a; return a>=0? (a+1)/2 : -((-a)/2); }
static void tighten(Oct&o){
  if(o.empty) return;
  ll *lo=o.lo,*hi=o.hi;
  for(int it=0;it<3;it++){
    hi[2]=min(hi[2], sadd(hi[0],hi[1]));  lo[2]=max(lo[2], sadd(lo[0],lo[1]));
    hi[3]=min(hi[3], sadd(hi[0],-lo[1])); lo[3]=max(lo[3], sadd(lo[0],-hi[1]));
    hi[0]=min(hi[0], fdiv(sadd(hi[2],hi[3])));  lo[0]=max(lo[0], cdiv(sadd(lo[2],lo[3])));
    hi[1]=min(hi[1], fdiv(sadd(hi[2],-lo[3]))); lo[1]=max(lo[1], cdiv(sadd(lo[2],-hi[3])));
    hi[0]=min(hi[0], sadd(hi[2],-lo[1])); lo[0]=max(lo[0], sadd(lo[2],-hi[1]));
    hi[0]=min(hi[0], sadd(hi[3], hi[1])); lo[0]=max(lo[0], sadd(lo[3], lo[1]));
    hi[1]=min(hi[1], sadd(hi[2],-lo[0])); lo[1]=max(lo[1], sadd(lo[2],-hi[0]));
    hi[1]=min(hi[1], sadd(hi[0],-lo[3])); lo[1]=max(lo[1], sadd(lo[0],-hi[3]));
    for(int i=0;i<4;i++) if(lo[i]>hi[i]){o.empty=true;return;}
  }
}
// shift: X += a, Y += b
static Oct shift(const Oct&o, ll a, ll b){ Oct r=o; if(o.empty) return r;
  ll d[4]={a,b,a+b,a-b}; for(int i=0;i<4;i++){ r.lo[i]=sadd(o.lo[i],d[i]); r.hi[i]=sadd(o.hi[i],d[i]); } return r; }
static bool joinInto(Oct&dst, const Oct&src){ // returns changed
  if(src.empty) return false; if(dst.empty){dst=src; return true;}
  bool ch=false; for(int i=0;i<4;i++){ if(src.lo[i]<dst.lo[i]){dst.lo[i]=src.lo[i];ch=true;} if(src.hi[i]>dst.hi[i]){dst.hi[i]=src.hi[i];ch=true;} } return ch; }

static void ranges(WDFA&d){
  // Bellman-Ford min and max path weight from state 0 over all words (state 0 reachable with weight 0).
  int n=d.n; for(int q=0;q<n;q++){d.rlo[q]=INF; d.rhi[q]=-INF;} d.rlo[0]=0; d.rhi[0]=0;
  for(int it=0;it<=n+1;it++){ bool ch=false;
    for(int q=0;q<n;q++) if(d.rlo[q]<INF) for(int b=0;b<2;b++){int t=d.to[q][b]; ll v=sadd(d.rlo[q],d.w[q][b]); if(v<d.rlo[t]){ d.rlo[t]= it>=n? -INF : v; ch=true;}}
    for(int q=0;q<n;q++) if(d.rhi[q]>-INF) for(int b=0;b<2;b++){int t=d.to[q][b]; ll v=sadd(d.rhi[q],d.w[q][b]); if(v>d.rhi[t]){ d.rhi[t]= it>=n? INF : v; ch=true;}}
    if(!ch) break; }
  // propagate infinities
  for(int it=0;it<n+1;it++) for(int q=0;q<n;q++) for(int b=0;b<2;b++){int t=d.to[q][b]; if(d.rlo[q]<=-INF && d.rlo[q]<INF) d.rlo[t]=-INF; if(d.rhi[q]>=INF) d.rhi[t]=INF;}
  for(int q=0;q<n;q++){ d.pred[q].clear(); }
  for(int q=0;q<n;q++) if(d.rlo[q]<INF) for(int b=0;b<2;b++) d.pred[d.to[q][b]].push_back({q,b});
}

struct Result { bool closed; int states; };
long long g_iters=0;
// returns true if closed (machine proven non-halting under this certificate)
bool closure(const TM&tm, const WDFA&L, const WDFA&R, int widenK, int maxWork, vector<Oct>*out=nullptr){
  int nL=L.n,nR=R.n; int NT=nL*6*2*nR;
  auto id=[&](int ql,int s,int b,int qr){return ((ql*6+s)*2+b)*nR+qr;};
  vector<Oct> V(NT); for(auto&o:V){o=full();o.empty=true;}
  vector<int> cnt(NT,0); vector<char> inq(NT,0); deque<int> wq;
  Oct init=full(); for(int i=0;i<4;i++){init.lo[i]=0;init.hi[i]=0;}
  int t0=id(0,0,0,0); V[t0]=init; wq.push_back(t0); inq[t0]=1;
  int work=0;
  auto meetR=[&](Oct o,const WDFA&D,int q,int form){ if(D.rlo[q]>o.lo[form]) o.lo[form]=D.rlo[q]; if(D.rhi[q]<o.hi[form]) o.hi[form]=D.rhi[q]; tighten(o); return o; };
  while(!wq.empty()){
    if(++work>maxWork) return false;
    int t=wq.front(); wq.pop_front(); inq[t]=0;
    int qr=t%nR; int r=t/nR; int b=r%2; r/=2; int s=r%6; int ql=r/6;
    const Oct&o=V[t]; if(o.empty) continue;
    if(s>=tm.ns || !tm.def[s][b]) return false; // halting reachable
    int nb=tm.wr[s][b], ns=tm.nxt[s][b];
    auto push=[&](int t2, const Oct&img){
      if(img.empty) return;
      Oct cur=V[t2]; if(joinInto(cur,img)){
        cnt[t2]++;
        if(cnt[t2]>widenK && !V[t2].empty){ for(int i=0;i<4;i++){ if(cur.lo[i]<V[t2].lo[i]) cur.lo[i]=-INF; if(cur.hi[i]>V[t2].hi[i]) cur.hi[i]=INF; } }
        tighten(cur); V[t2]=cur; if(!inq[t2]){inq[t2]=1; wq.push_back(t2);} }
    };
    if(tm.mv[s][b]>0){
      int ql2=L.to[ql][nb]; Oct a=shift(o, L.w[ql][nb], 0); a=meetR(a,L,ql2,0);
      if(a.empty) continue;
      for(auto [p,c]: R.pred[qr]){ Oct img=shift(a,0,-R.w[p][c]); img=meetR(img,R,p,1); push(id(ql2,ns,c,p),img); }
    } else {
      int qr2=R.to[qr][nb]; Oct a=shift(o,0,R.w[qr][nb]); a=meetR(a,R,qr2,1);
      if(a.empty) continue;
      for(auto [p,c]: L.pred[ql]){ Oct img=shift(a,-L.w[p][c],0); img=meetR(img,L,p,0); push(id(p,ns,c,qr2),img); }
    }
  }
  g_iters+=work;
  if(out) *out=V;
  return true;
}

// enumerate canonical WDFAs with n states and weights in [-W,W]; transition (0,0) fixed to (0,0).
int g_maxNZ=99; bool g_signfix=false;
void enumWDFA(int n,int W, vector<WDFA>&out, bool requireWeight){
  vector<pair<int,int>> slots; for(int q=0;q<n;q++) for(int b=0;b<2;b++) if(!(q==0&&b==0)) slots.push_back({q,b});
  int S=slots.size(); WDFA d; d.n=n; d.to[0][0]=0; d.w[0][0]=0;
  function<void(int,int)> rec=[&](int i,int maxUsed){
    if(i==S){ if(maxUsed!=n-1) return; bool anyw=false; for(int q=0;q<n;q++)for(int b=0;b<2;b++) if(d.w[q][b]) anyw=true; if(requireWeight&&!anyw) return; int nz=0,first=0; for(int q=0;q<n;q++)for(int b=0;b<2;b++) if(d.w[q][b]){nz++; if(!first) first=d.w[q][b];} if(nz>g_maxNZ) return; if(g_signfix&&first<0) return; WDFA e=d; ranges(e); out.push_back(e); return; }
    auto [q,b]=slots[i]; if(q>maxUsed) return; // state q unreachable so far in canonical order
    for(int t=0;t<=min(n-1,maxUsed+1);t++) for(int w=-W;w<=W;w++){ d.to[q][b]=t; d.w[q][b]=w; rec(i+1, max(maxUsed,t)); }
  };
  rec(0,0);
}

int main(int argc,char**argv){
  // usage: wfar <listfile> nL nR W widenK maxWork [mode]
  // mode 0: weighted; mode 1: unweighted (all weights 0) as FAR baseline
  if(argc<7){fprintf(stderr,"usage\n");return 1;}
  ifstream f(argv[1]); int nL=atoi(argv[2]), nR=atoi(argv[3]), W=atoi(argv[4]), K=atoi(argv[5]), MW=atoi(argv[6]);
  int mode=argc>7?atoi(argv[7]):0;
  if(getenv("MAXNZ")) g_maxNZ=atoi(getenv("MAXNZ"));
  vector<WDFA> AL,AR; g_signfix=true; enumWDFA(nL, mode==1?0:W, AL, false); g_signfix=false; enumWDFA(nR, mode==1?0:W, AR, false);
  fprintf(stderr,"automata: L %zu R %zu\n",AL.size(),AR.size());
  string m;
  while(f>>m){
    TM tm=parse(m); auto t0=chrono::steady_clock::now(); bool ok=false; long long tried=0; size_t fi=0,fj=0;
    for(size_t i=0;i<AL.size()&&!ok;i++) for(size_t j=0;j<AR.size()&&!ok;j++){ tried++; if(closure(tm,AL[i],AR[j],K,MW)){ok=true;fi=i;fj=j;} }
    double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    if(ok && argc>8){ vector<Oct> V; closure(tm,AL[fi],AR[fj],K,MW,&V); string fn=string(argv[8])+"/"+m+".wcert"; FILE*cf=fopen(fn.c_str(),"w");
      const WDFA&a=AL[fi],&b=AR[fj]; fprintf(cf,"machine %s\n",m.c_str());
      fprintf(cf,"L %d",a.n); for(int q=0;q<a.n;q++)for(int c=0;c<2;c++) fprintf(cf," %d %d",a.to[q][c],a.w[q][c]); fprintf(cf,"\n");
      fprintf(cf,"R %d",b.n); for(int q=0;q<b.n;q++)for(int c=0;c<2;c++) fprintf(cf," %d %d",b.to[q][c],b.w[q][c]); fprintf(cf,"\n");
      int nR=b.n; for(int t=0;t<(int)V.size();t++) if(!V[t].empty){ int qr=t%nR,r=t/nR,bb=r%2; r/=2; int s=r%6, ql=r/6;
        fprintf(cf,"V %d %d %d %d",ql,s,bb,qr); for(int i=0;i<4;i++){ auto pr=[&](ll x){ if(x>=INF) fprintf(cf," inf"); else if(x<=-INF) fprintf(cf," -inf"); else fprintf(cf," %lld",x);}; pr(V[t].lo[i]); pr(V[t].hi[i]); } fprintf(cf,"\n"); }
      fclose(cf); }
    if(ok){ const WDFA&a=AL[fi],&b=AR[fj]; printf("CLOSED %s nL=%d nR=%d L=",m.c_str(),nL,nR);
      for(int q=0;q<a.n;q++)for(int c=0;c<2;c++) printf("%d:%+d,",a.to[q][c],a.w[q][c]); printf(" R=");
      for(int q=0;q<b.n;q++)for(int c=0;c<2;c++) printf("%d:%+d,",b.to[q][c],b.w[q][c]); printf(" tried=%lld t=%.2f\n",tried,sec);}
    else printf("OPEN %s tried=%lld t=%.2f\n",m.c_str(),tried,sec);
    fflush(stdout);
  }
}
