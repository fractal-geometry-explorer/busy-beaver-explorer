// FAR with a hand-designed token DFA for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA (mirrored: original left side abstracted)
#include "farclosure.h"
using namespace std; typedef long long ll;
static int CAP=8, K=6, MODR=1, K2=40;
struct St { int S; vector<int> w; int p; };
static map<string,int> ids; static vector<St> sts;
static string key(const St& s){ string k=to_string(s.S)+"|"; for(int t:s.w) k+=to_string(t)+","; k+="|"+to_string(s.p); return k; }
static int intern(const St& s){ auto k=key(s); auto it=ids.find(k); if(it!=ids.end()) return it->second; int i=sts.size(); ids[k]=i; sts.push_back(s); return i; }
// hand grammar S over tokens (t = ones before a 0; big = t>=BIGT). DIG mode: 0 = alignment+last token, 1 = scan
static int BIGT=7, DIGMODE=0;
static int J=2;
static set<pair<int,int>> junkUsed;
enum {BL=0, W1B=1, W1S=2, TR=3, W0=4, P1=5, P2=6, JUNK=99, DIG=500};
static int SMALLW=64;
static int Sd(int S,int t){
  // S = sub + 1000*wall + 100000*post ; post = the wall came right after a trail block
  bool big = t>=BIGT; int sub=S%1000, wl=(S/1000)%100, post=S/100000;
  auto mk=[&](int sb,int w,int p){ return sb+1000*w+100000*p; };
  if(sub==BL){ if(t==0) return mk(BL,0,0); if(t==3) return mk(P1,0,0); if(t>=2) return mk(big?W1B:W1S,t,0); }
  else if(sub==P1){ if(t==3) return mk(P2,0,0); if(t==0) return mk(W0,3,0); }
  else if(sub==P2){ if(t>=2) return mk(big?W1B:W1S,t,0); }
  else if(sub==W1B){ if(t==2) return mk(TR,wl,0); if(t==0) return mk(W0,wl,post); }
  else if(sub==W1S){ if(t==0) return mk(W0,wl,post); if(t==2 && wl>=9) return mk(TR,wl,0); }
  else if(sub==TR){ if(t>=2) return mk(big?W1B:W1S,t,1); }
  else if(sub==W0){ if(t==3||t==4) return mk(DIG,wl,post); }
  else if(sub>=DIG && sub<DIG+200){ int x=sub-DIG; int par=x%2;
    if(!big){
      if(post && wl<SMALLW){ if(!((par==0&&t==2)||(par==1&&t==3))) { junkUsed.insert({S,t}); return mk(JUNK,0,0);} }
      return mk(DIG + (1-par) + 2*(J>=1? t:0), wl, post); } }
  else if(sub==JUNK) return S;
  junkUsed.insert({S,t});
  return mk(JUNK,0,0);
}
static ll delta(ll r, ll b){
  St s=sts[r];
  if(b==1){ if(s.p<CAP+MODR-1) s.p++; else s.p=CAP; return intern(s); }
  int t=s.p; s.p=0;
  if(s.S==0 && s.w.empty() && t==0) return intern(s);
  s.w.push_back(t);
  { int sub=s.S%1000, wl=(s.S/1000)%100, post=s.S/100000;
    bool early = (sub==BL||sub==P1||sub==P2) || (!post && wl<64 && (sub==W1S||sub==W0||(sub>=DIG&&sub<DIG+200)));
    int lim = early? K2 : K;
    while((int)s.w.size()>lim){ s.S=Sd(s.S,s.w[0]); s.w.erase(s.w.begin());
      sub=s.S%1000; wl=(s.S/1000)%100; post=s.S/100000;
      early = (sub==BL||sub==P1||sub==P2) || (!post && wl<64 && (sub==W1S||sub==W0||(sub>=DIG&&sub<DIG+200)));
      lim = early? K2 : K; } }
  return intern(s);
}
int main(int argc,char**argv){
  string M="1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA";
  if(argc>1) K=atoi(argv[1]); if(argc>2) CAP=atoi(argv[2]); if(argc>4) J=atoi(argv[4]); if(argc>5) MODR=atoi(argv[5]); if(argc>6) BIGT=atoi(argv[6]); if(getenv("SMALLW")) SMALLW=atoi(getenv("SMALLW")); if(getenv("K2")) K2=atoi(getenv("K2")); ll maxEv=argc>3?atoll(argv[3]):50000000;
  St z{0,{},0}; intern(z);
  if(getenv("REAL")){ ll N=atoll(getenv("REAL"));
    const char* tb[6][2]={{"1RB","0LA"},{"1RC","---"},{"0LD","1RD"},{"0RB","0RE"},{"0RF","0LD"},{"1LF","0LA"}};
    vector<int> Lc; vector<ll> Ls{0}; vector<int> Rc; int head=0,q=0; set<pair<int,ll>> real;
    for(ll i=0;i<N;i++){ ll r=delta(Ls.back(),head); real.insert({q,r}); real.insert({q+8,Ls.back()}); if(Rc.empty()&&head==0) real.insert({q+16,Ls.back()});
      const char* x=tb[q][head]; if(x[0]=='-') break; int w=x[0]-'0';
      if(x[1]=='R'){ Lc.push_back(w); Ls.push_back(delta(Ls.back(),w)); if(Rc.empty()) head=0; else {head=Rc.back(); Rc.pop_back();} }
      else { Rc.push_back(w); if(Lc.empty()) head=0; else {head=Lc.back(); Lc.pop_back(); Ls.pop_back();} }
      q=x[2]-'A'; }
    FILE*g=fopen("realc.txt","w"); for(auto&p:real) fprintf(g,"%d %s\n",p.first,key(sts[p.second]).c_str()); fclose(g);
    fprintf(stderr,"real pairs %zu dfa %zu junk:",real.size(),sts.size()); for(auto&j:junkUsed) fprintf(stderr," (%d,%d)",j.first,j.second); fprintf(stderr,"\n"); junkUsed.clear(); if(getenv("ONLYREAL")) return 0; }
  FarTM tm=far_parse(M,true); ll cnt=0;
  FarResult r=far_closure(tm,[&](ll a,ll b){return delta(a,b);},maxEv,1LL<<60,&cnt);
  printf("status=%d events=%lld dfa=%zu junk:",r.status,r.events,sts.size());
  for(auto&j:junkUsed) printf(" (%d,%d)",j.first,j.second); printf("\n");
  FILE*f=fopen("states.txt","w"); for(size_t i=0;i<sts.size();i++) fprintf(f,"%zu %s\n",i,key(sts[i]).c_str()); fclose(f);
}
