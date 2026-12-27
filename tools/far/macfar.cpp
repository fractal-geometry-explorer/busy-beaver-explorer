// macfar: busycoq FAR closure with a DFA that reads the abstracted side as words of a machine-specific vocabulary
// (the "macro alphabet" of a draft rule table, tools/ruledraft) instead of raw cells or generic run tokens (tokfar).
//
// The cell DFA is tokenizer x token automaton, read from the blank far end toward the head:
//   tokenizer   greedy longest match of the vocabulary words, with the pending cells kept in the state; cells that
//               start no word are literal tokens. Zeros before the first 1 are ignored, so the blank end is state 0.
//   automaton   the last WIN blocks, a block being a run of one token with its length kept exactly below CAP and
//               as CAP + (n - CAP) mod MOD from there on (CAP = 0: no merging, a plain window of the last WIN
//               tokens), times the number of closed blocks mod CNT.
// Any hit is an ordinary cell DFA (written as a .dfa table for far_table_coq.py), so the search cannot be unsound
// beyond farclosure.h itself.
//
// usage: macfar MACHINE MIRROR WORDS WIN CAP MOD CNT MAXEVENTS MAXDFA [out.dfa]
//   WARM=N in the environment: warm start, see main.
//   WORDS: comma-separated, as written on the tape from left to right ("-" for none). MIRROR=0 abstracts the right
//   half, 1 the left half.
// prints: CLOSED / NOTFOUND / LIMIT ...
#include "farclosure.h"
using namespace std;
typedef long long ll;

static vector<string> W;                 // words in reading order (far end toward head)
static int WIN, CAP, MOD, CNT;
struct St { bool started; string buf; vector<pair<int,int>> win; int cnt; int open; // open: 1 if last block is open (CAP>0)
  bool operator<(const St& o) const { return tie(started,buf,win,cnt) < tie(o.started,o.buf,o.win,o.cnt); } };
static map<St,ll> ids; static vector<St> sts; static vector<array<ll,2>> memo;
static ll intern(const St& s){ auto it=ids.find(s); if(it!=ids.end()) return it->second; ll k=sts.size(); ids[s]=k; sts.push_back(s); memo.push_back({-1,-1}); return k; }
static bool properPrefix(const string& b){ for(auto& w:W) if(w.size()>b.size() && w.compare(0,b.size(),b)==0) return true; return false; }
static void emit(St& s, int tok){
  if(CAP>0 && !s.win.empty() && s.win.back().first==tok){ int& n=s.win.back().second; n++; if(n>=CAP+MOD) n-=MOD; return; }
  s.win.push_back({tok,1}); s.cnt=(s.cnt+1)%CNT;
  if((int)s.win.size()>WIN) s.win.erase(s.win.begin());
}
static ll deltaCell(ll r, ll b){
  if(memo[r][b]>=0) return memo[r][b];
  St s=sts[r];
  if(!s.started && b==0){ return memo[r][b]=r; }
  s.started=true; s.buf.push_back('0'+b);
  while(!s.buf.empty() && !properPrefix(s.buf)){
    int best=-1; for(int i=0;i<(int)W.size();i++) if(W[i].size()<=s.buf.size() && s.buf.compare(0,W[i].size(),W[i])==0 && (best<0||W[i].size()>W[best].size())) best=i;
    if(best>=0){ emit(s,2+best); s.buf.erase(0,W[best].size()); }
    else { emit(s,s.buf[0]-'0'); s.buf.erase(0,1); }
  }
  ll t=intern(s); return memo[r][b]=t;
}
int main(int argc,char**argv){
  if(argc<10){ fprintf(stderr,"usage: macfar MACHINE MIRROR WORDS WIN CAP MOD CNT MAXEVENTS MAXDFA [out.dfa]\n"); return 2; }
  string M=argv[1]; int mir=atoi(argv[2]); string ws=argv[3]; WIN=atoi(argv[4]); CAP=atoi(argv[5]); MOD=max(1,atoi(argv[6])); CNT=max(1,atoi(argv[7]));
  ll maxEv=atoll(argv[8]), maxDfa=atoll(argv[9]);
  if(ws!="-"){ stringstream ss(ws); string w; while(getline(ss,w,',')) if(!w.empty()){ if(!mir) reverse(w.begin(),w.end()); if(w.find('1')!=string::npos || w.size()==1) W.push_back(w); } }
  FarTM tm=far_parse(M,mir);
  St s0; s0.started=false; s0.cnt=0; s0.open=0; intern(s0);
  ll cnt=0; FarResult r;
  // WARM=N: start from the last configuration within the first N steps in which the head stands on the far-left
  // visited cell (so the exact half is blank), instead of from the blank tape. The machine reaches that
  // configuration, so a closure from it still proves that it never halts.
  ll q0=0, r0=0, warmStep=0; vector<pair<ll,ll>> seeds;
  if(getenv("WARM")){ ll N=atoll(getenv("WARM")); const int C=1<<22; vector<char> tp(2*C,0);
    for(int pass=0;pass<2;pass++){ fill(tp.begin(),tp.end(),0); ll p=C,q=0,lo=C,last=0; ll lim=pass?warmStep:N;
      for(ll i=1;i<=lim;i++){ int b=tp[p]; if(tm.n[q][b]<0){ printf("HALTS %s at step %lld\n",M.c_str(),i); return 0; }
        tp[p]=tm.w[q][b]; p+=tm.d[q][b]; q=tm.n[q][b]; if(p<=1||p>=2*C-1){ lim=i; break; } if(p<=lo){ lo=p; last=i; } }
      if(!pass){ warmStep=last; continue; }
      q0=q; ll hi=2*C-1; while(hi>p && !tp[hi]) hi--; ll s=0;
      for(ll x=hi;x>=p;x--){ ll t=deltaCell(s,tp[x]); seeds.push_back({t,tp[x]+2*s}); s=t; } r0=s; } }
  try { r=far_closure(tm,[&](ll a,ll b){ ll t=deltaCell(a,b); cnt=(ll)sts.size(); return t; },maxEv,maxDfa,&cnt,q0,r0,&seeds); }
  catch(bad_alloc&){ r={2,0,0}; }
  const char* v=r.status==0?"CLOSED":r.status==1?"NOTFOUND":"LIMIT";
  printf("%s %s mir=%d win=%d cap=%d mod=%d cnt=%d words=%s warm=%lld dfa=%zu events=%lld\n",v,M.c_str(),mir,WIN,CAP,MOD,CNT,ws.c_str(),warmStep,sts.size(),r.events);
  if(r.status==0 && argc>10){
    // total table over the interned states (complete it: every state gets both successors)
    for(size_t i=0;i<sts.size();i++) for(int b=0;b<2;b++) deltaCell(i,b);
    FILE* f=fopen(argv[10],"w"); fprintf(f,"%s %d %zu\n",M.c_str(),mir,sts.size());
    for(size_t i=0;i<sts.size();i++) fprintf(f,"%lld %lld\n",memo[i][0],memo[i][1]); fclose(f);
  }
  return 0;
}
