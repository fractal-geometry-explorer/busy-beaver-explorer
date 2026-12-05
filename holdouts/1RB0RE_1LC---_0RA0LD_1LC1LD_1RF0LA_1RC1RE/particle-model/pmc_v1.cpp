// Cycle-level particle model of 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE (and its twins via start state).
// Tape at a sweep start: gadget block, then blocks 1^k0 (k>=0); runs of k=3 coded as negative counts.
// One cycle = local updates of clusters (non-background blocks between background runs), each computed once by
// running the real machine on the cluster with padding (memoized). Validated against the machine (see README).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <unordered_map>
#include <algorithm>
using namespace std;
typedef long long ll; typedef unsigned long long u64;
static const int W[6][2]={{1,0},{1,-1},{0,0},{1,1},{1,0},{1,1}};
static const int Mv[6][2]={{1,1},{-1,0},{1,-1},{-1,-1},{1,-1},{1,1}};
static const int Nx[6][2]={{1,4},{2,-1},{0,3},{2,3},{5,0},{2,4}};
const int PAD=2;
struct Res{ bool passes; vector<ll> body; ll dL,dR,n; bool halt; };
static unordered_map<string,Res> memo;
static vector<uint8_t> tocells(ll g,const vector<ll>&rest){ vector<uint8_t> c; for(ll i=0;i<g;i++)c.push_back(1); c.push_back(0);
  for(ll b:rest){ if(b<0){ for(ll j=0;j<-b;j++){c.push_back(1);c.push_back(1);c.push_back(1);c.push_back(0);} } else { for(ll i=0;i<b;i++)c.push_back(1); c.push_back(0);} } return c; }
static void parse(const vector<uint8_t>&c,size_t a,size_t b,ll&g,vector<ll>&out){ out.clear(); ll k=0; bool first=true;
  for(size_t i=a;i<b;i++){ if(c[i]){k++;continue;} if(first){g=k;first=false;} else if(k==3){ if(!out.empty()&&out.back()<0) out.back()--; else out.push_back(-1);} else out.push_back(k); k=0; }
  if(k){ fprintf(stderr,"trailing ones\n"); exit(2);} }
// run one cycle on cells (sweep start: F on cell 1). returns false on halt
static bool runcycle(const vector<uint8_t>&cells, vector<uint8_t>&out, ll&n, ll&maxp){
  const int OFF=64; vector<uint8_t> t(OFF); t.insert(t.end(),cells.begin(),cells.end()); t.resize(t.size()+64,0);
  ll p=OFF+1; int s=5; n=0; maxp=p; ll lo=p; ll off=OFF;
  while(true){ int x=t[p]; int nx=Nx[s][x]; if(nx<0) return false; t[p]=W[s][x]; p+=Mv[s][x]; s=nx; n++; if(p>maxp)maxp=p; if(p<lo)lo=p;
    if(p+3>=(ll)t.size()) t.resize(t.size()+64,0);
    if(p<3){ t.insert(t.begin(),64,0); p+=64; off+=64; lo+=64; maxp+=64; }
    if(s==5 && t[p-1]==1){ bool ok=true; for(ll i=lo-1;i<p-1;i++) if(t[i]){ok=false;break;} if(ok) break; }
    if(n>100000000){ fprintf(stderr,"local run too long\n"); exit(3);} }
  ll hi=t.size(); while(hi>0&&!t[hi-1]) hi--; out.assign(t.begin()+(p-1),t.begin()+hi); out.push_back(0); maxp-=off; return true; }
static const Res& local(char left,char right,const vector<ll>&cl){
  string key; key+=left; key+=right; key.append((const char*)cl.data(),cl.size()*sizeof(ll));
  auto it=memo.find(key); if(it!=memo.end()) return it->second;
  ll g; vector<ll> rest;
  if(left=='G'){ g=cl[0]; rest.assign(cl.begin()+1,cl.end()); } else { g=4; rest.push_back(-PAD); rest.insert(rest.end(),cl.begin(),cl.end()); }
  if(right=='p'){ rest.push_back(-PAD); rest.push_back(2); rest.push_back(-PAD);} else if(right=='f') rest.push_back(-PAD);
  vector<uint8_t> c=tocells(g,rest); ll fake=(ll)c.size()-(4*PAD+3);
  vector<uint8_t> out; ll n,maxp; Res r; r.halt=false; r.dL=r.dR=0;
  if(!runcycle(c,out,n,maxp)){ r.halt=true; r.passes=false; r.n=n; return memo[key]=r; }
  r.n=n;
  if(right=='p' && maxp<fake){ r.passes=false; return memo[key]=r; }
  r.passes=true; ll g2; vector<ll> r2; parse(out,0,out.size(),g2,r2);
  vector<ll> body;
  if(left=='M'){ if(!(g2==4&&!r2.empty()&&r2[0]<0)){ fprintf(stderr,"bad M decode\n"); exit(4);} r.dL=-r2[0]-PAD; body.assign(r2.begin()+1,r2.end()); }
  else { body.push_back(g2); body.insert(body.end(),r2.begin(),r2.end()); }
  if(right=='p'){ size_t m=body.size(); if(!(m>=3&&body[m-1]==-1&&body[m-2]==2&&body[m-3]<0)){ r.passes=false; r.body.clear(); return memo[key]=r; }
    if(false){ fprintf(stderr,"bad pad decode %c:",left); for(ll x:cl) fprintf(stderr," %lld",x); fprintf(stderr," ->"); for(ll x:body) fprintf(stderr," %lld",x); fprintf(stderr,"\n"); exit(4);} r.dR=-body[m-3]-PAD-1; body.resize(m-3); }
  else if(right=='f'){ if(maxp >= (ll)c.size()-4*PAD+2){ r.passes=false; r.body.clear(); return memo[key]=r; } // left the window
    if(!body.empty()&&body.back()<0){ r.dR=-body.back()-PAD; body.pop_back(); } else r.dR=-PAD; }
  r.body=body; return memo[key]=r; }

static u64 HR=0x9E3779B97F4A7C15ULL|1, HRI=0;
struct Model{
  u64 hash(){ // sum over cells of t[i]*r^(i+1), i from -1 (gadget's first cell) -- same as eqh.c
    if(!HRI){ HRI=HR; for(int i=0;i<6;i++) HRI*=2-HR*HRI; }
    u64 h=0, pw=1; // r^0 at cell -1
    auto cell=[&](int v){ if(v) h+=pw; pw*=HR; };
    for(size_t i=rv.size();i-->0;){ ll b=rv[i]; if(b<0){ for(ll j=0;j<-b;j++){cell(1);cell(1);cell(1);cell(0);} } else { for(ll j=0;j<b;j++) cell(1); cell(0);} }
    return h*HRI; }
  // tape stored reversed: tape[size-1] = gadget; tokens: >=0 block, <0 background run
  vector<ll> rv; u64 steps=0, cycles=0;
  // stats
  u64 fullSweeps=0, wide=0;
  void push(vector<ll>&v,ll x){ if(x<0&&!v.empty()&&v.back()<0) v.back()+=x; else v.push_back(x); }
  bool cycle(){
    // read clusters from the back of rv
    vector<ll> outp; // new prefix in forward order
    ll carry=0; ll acc=0; int npad=0; ll gapcost=0;
    vector<ll> cl; size_t pos=rv.size(); // next token index = pos-1
    bool first=true; ll gap=0;
    while(true){
      // gather cluster: tokens >=0 until a background run or end
      cl.clear();
      if(!first){ gap=-rv[pos-1]; pos--; }
      while(pos>0 && rv[pos-1]>=0){ cl.push_back(rv[pos-1]); pos--; }
      char left=first?'G':'M'; char right; bool last=(pos==0);
      const Res* r;
      if(last){ right='e'; r=&local(left,right,cl); }
      else { r=&local(left,'p',cl); right='p';
        if(r->halt){ return false; }
        if(!r->passes){
          // turning window: add following tokens until a gap >=3 or end
          vector<ll> win=cl; int thr=3;
          while(true){
            while(pos>0){ ll g2=-rv[pos-1]; if(g2>=thr) break; win.push_back(rv[pos-1]); pos--; while(pos>0&&rv[pos-1]>=0){ win.push_back(rv[pos-1]); pos--; } }
            right= pos>0 ? 'f':'e'; r=&local(left,right,win);
            if(r->halt || right=='e' || r->passes) break;
            thr=1<<30; // head left the window: take the next cluster too and retry
            win.push_back(rv[pos-1]); pos--; while(pos>0&&rv[pos-1]>=0){ win.push_back(rv[pos-1]); pos--; } thr=3; wide++;
          }
          cl=win;
        }
      }
      if(r->halt) return false;
      ll pc=0; if(left=='M') pc+=6*PAD+4*(PAD+r->dL); if(right=='p'){ pc+=6*PAD+4*(PAD+r->dR+1); npad++; }
      acc+=r->n-pc;
      if(!first){ ll ng=gap+carry+r->dL; if(ng<0){ fprintf(stderr,"negative gap\n"); exit(5);} gapcost+=6*gap+4*ng; if(ng>0) push(outp,-ng); }
      for(ll b:r->body) push(outp,b);
      carry=r->dR; first=false;
      if(right!='p'){ if(right=='e') fullSweeps++; break; }
    }
    // remaining tail rv[0..pos): first token is a gap (background) if pos>0
    rv.resize(pos);
    if(pos>0){ if(rv[pos-1]>=0){ fprintf(stderr,"tail not gap\n"); exit(6);} rv[pos-1]-=carry; if(rv[pos-1]==0) rv.pop_back(); else if(rv[pos-1]>0){fprintf(stderr,"neg tail gap\n");exit(6);} }
    // append outp reversed, merging background runs at the junction
    for(size_t i=outp.size();i-->0;){ ll x=outp[i]; if(x<0&&!rv.empty()&&rv.back()<0) rv.back()+=x; else rv.push_back(x); }
    steps+=acc-20*npad+gapcost; cycles++;
    return true;
  }
  string str(size_t maxlen=0){ string o; char buf[32]; vector<ll> v(rv.rbegin(),rv.rend()); if(!v.empty()&&v[0]==3){ v[0]=-1; if(v.size()>1&&v[1]<0){ v[1]--; v.erase(v.begin()); } }
    for(size_t j=0;j<v.size();j++){ ll b=v[j]; if(b<0){ if(b==-1) o+='.'; else { snprintf(buf,32,"(%lld)",-b); o+=buf; } } else if(b<10) o+=char('0'+b); else { snprintf(buf,32,"[%lld]",b); o+=buf; } if(maxlen&&o.size()>maxlen) break; } return o; }
};
// raw machine to the first sweep start at or after step S
static void rawstart(int s0,ll S,Model&M){
  ll N=1<<22; vector<uint8_t> t(N); ll p=N/2,lo=p; int s=s0; ll k=0;
  while(true){ int x=t[p]; if(k>=S && s==5 && t[p-1]==1){ bool ok=true; for(ll i=lo-1;i<p-1;i++) if(t[i]){ok=false;break;} if(ok) break; }
    int nx=Nx[s][x]; if(nx<0){ printf("raw halt\n"); exit(0);} t[p]=W[s][x]; p+=Mv[s][x]; s=nx; if(p<lo)lo=p; k++; }
  ll hi=N; while(!t[hi-1]) hi--; vector<uint8_t> c(t.begin()+p-1,t.begin()+hi); c.push_back(0);
  ll g; vector<ll> rest; parse(c,0,c.size(),g,rest); M.rv.clear(); for(size_t i=rest.size();i-->0;) M.rv.push_back(rest[i]); M.rv.push_back(g); M.steps=k; }
void transcheck(){
  // for every memoized (M,p) passing cluster, apply the (M,p) rule again and test: same cluster, dL1+dL2=-1, dR1+dR2=+1
  vector<pair<string,Res>> items(memo.begin(),memo.end()); u64 ok=0,bad=0;
  for(auto&kv:items){ const string&k=kv.first; if(k[0]!='M'||k[1]!='p') continue; const Res&r=kv.second; if(!r.passes||r.halt) continue;
    vector<ll> cl((k.size()-2)/sizeof(ll)); memcpy(cl.data(),k.data()+2,cl.size()*sizeof(ll));
    if(r.body.empty()||r.body[0]<0||r.body.back()<0){ bad++; printf("edge %zu\n",cl.size()); continue; }
    Res r2=local('M','p',r.body);
    bool good = r2.passes && r2.body==cl && r.dL+r2.dL==-1 && r.dR+r2.dR==1;
    if(good) ok++; else { bad++; if(bad<30){ printf("not translator:"); for(ll x:cl) printf(" %lld",x); printf(" -> "); for(ll x:r.body) printf(" %lld",x); printf(" [%lld %lld] -> ",r.dL,r.dR); for(ll x:r2.body) printf(" %lld",x); printf(" [%lld %lld]\n",r2.dL,r2.dR);} }
  }
  printf("translators %llu, others %llu\n",ok,bad);
}
int main(int argc,char**argv){
  int s0=atoi(argv[1]); ll S=atoll(argv[2]); double maxsteps=atof(argv[3]); ll every=atoll(argv[4]); int width=argc>5?atoi(argv[5]):0; ll hev=argc>6?atoll(argv[6]):0;
  Model M; rawstart(s0,S,M);
  while((double)M.steps<maxsteps){
    if(every && M.cycles%every==0){ printf("%llu %llu tokens=%zu memo=%zu full=%llu",M.steps,M.cycles,M.rv.size(),memo.size(),M.fullSweeps); if(width) printf(" %s",M.str(width).substr(0,width).c_str()); printf("\n"); fflush(stdout);}
    if(hev && M.cycles%hev==0) printf("H %llu %llu %llu\n",M.cycles,M.steps,M.hash());
    if(!M.cycle()){ printf("HALT in local rule at cycle %llu steps~%llu\n",M.cycles,M.steps); return 0; }
  }
  if(getenv("TCHECK")) transcheck();
  printf("END steps=%llu cycles=%llu tokens=%zu memo=%zu full=%llu wide=%llu\n",M.steps,M.cycles,M.rv.size(),memo.size(),M.fullSweeps,M.wide);
}
