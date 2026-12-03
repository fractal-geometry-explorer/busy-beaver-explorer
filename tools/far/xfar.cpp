// xfar: learn a crossing-history automaton from the run of a two-symbol machine and test it with busycoq's FAR
// closure (verify/CTL.v, module FAR), reimplemented here event for event.  If the closure holds, write the DFA as an
// explicit table and a Coq file that asks busycoq's FAR checker to verify it.
//
// The idea is the generator of busycoq BB6 verify/SpaghettiS16FAR.v, made generic.  FAR keeps the tape left of the
// head exactly (as a stack) and abstracts the tape right of the head by a DFA read from the blank far right end
// toward the head.  We run the machine from blank tape and label every cell boundary b by
//   (crossing histories of b in the previous D epochs, crossings of b so far in this epoch)
// where an epoch ends when the head makes a new extreme cell at end E after having left it by >= G cells (as in
// tools/c/xseq.c).  A crossing is the pair (new state, direction); histories can be cut to their last K crossings.
// Whenever a cell i is right of the head, the edge label(i+1) --tape[i]--> label(i) is recorded.  The edges form an
// NFA; its subset construction, done lazily from the set reached by reading blanks, is the DFA handed to FAR.
// Labels, epochs and cuts are only heuristics: the Coq checker re-does the closure and accepts any DFA that closes.
//
// usage: xfar MACHINE STEPS [mirror=0|1] [E=0|1 epoch end: 0 right, 1 left, 2 none] [D=depth] [K=cut, 0 = none]
//             [G=20] [out=prefix]
// prints CLOSED (with the DFA size) or the reason it failed.
#include "farclosure.h"
using namespace std;
typedef long long ll; typedef unsigned long long ull;
int NS; int Tw[8][2], Td[8][2], Tn[8][2]; // Td: +1 R, -1 L; Tn -1 halt

// ---------------- learning ----------------
struct VH { template<class V> size_t operator()(const V&v) const { ull h=1469598103934665603ULL; for(auto x:v){ h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2); h*=1099511628211ULL;} return h; } };
unordered_map<vector<ull>,int,VH> labid; vector<vector<ull>> labv;
int lab(const vector<ull>&v){ auto it=labid.find(v); if(it!=labid.end()) return it->second; int id=labv.size(); labid[v]=id; labv.push_back(v); return id; }
// history trie for uncut histories
unordered_map<ull,ull> trie; ull trieN=1;
ull hext(ull h,int ev,int K){ if(K>0){ ull m = (K>=8)? ~0ULL : ((1ULL<<(8*K))-1); return (((h<<8)|(ull)(ev+1))&m); }
  ull k=h*64+ev; auto it=trie.find(k); if(it!=trie.end()) return it->second; trie[k]=++trieN; return trieN; }
unordered_set<ull> edges; // (from,b,to) packed: from<<33 | b<<32 | to  (labels < 2^31)
vector<vector<int>> nfa[2]; // nfa[b][x] = successors


// test oracle: the hand-written DFA of busycoq BB6 verify/M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.v
static const int pre_f[]={28,0,0,10,0,31,13,0,32,29,22,20,34,18,27,36,37,0,0,33,23,6,11,30,0,0,0,0,9,0,27,0,19,7,35,0,0,16};
static const int pre_t[]={1,9,3,8,0,11,0,20,0,6,0,0,0,7,0,27,0,2,5,0,19,12,16,0,0,26,25,15,0,14,24,22,0,10,0,13,0,4};
static const int pre_B[]={0,0,0,0,0,0,0,8,0,5,0,4,0,0,0,0,25,0,10,0,17,0,0,18,0,0,0,23,2,12,21,0,0,9,0,0,0,15};
static ull lk(const int*t,ull x){ return x<38? t[x]:0; }
static ull thf(ull n,ull s){ for(ull i=0;i<n;i++) s=lk(pre_f,s); return s; }
static ull push_(ull x,ull b){ ull z=x&3, n=(x>>2)&15, s=x>>6;
  if(b==0){ if(x==0||z==2) return x; if(z==1) return (lk(pre_B,thf(n,s))<<6)|2; return x|1; }
  if(z==1) s=lk(pre_t,thf((n-1)&((1ULL<<63)-1),s)); n = (z==0)? (n==8?7:n+1) : 1; return (s<<6)|(n<<2); }
static ull testdfa(ull x,int b){ return (push_(x>>1,x&1)<<1)|(ull)b; }
int main(int argc,char**argv){
  if(argc<3){ fprintf(stderr,"usage\n"); return 1; }
  string M=argv[1]; ll T=atoll(argv[2]); int mir=argc>3?atoi(argv[3]):0; int E=argc>4?atoi(argv[4]):1;
  int D=argc>5?atoi(argv[5]):1; int K=argc>6?atoi(argv[6]):0; int G=argc>7?atoi(argv[7]):20; string out=argc>8?argv[8]:"";
  NS=(M.size()+1)/7;
  for(int s=0;s<NS;s++)for(int b=0;b<2;b++){ string x=M.substr(7*s+3*b,3); if(x[0]=='-'||x[2]=='-'||x[2]=='Z'){Tn[s][b]=-1;Tw[s][b]=1;Td[s][b]=1;continue;}
    Tw[s][b]=x[0]-'0'; Td[s][b]=(x[1]=='R')?1:-1; if(mir) Td[s][b]=-Td[s][b]; Tn[s][b]=x[2]-'A'; }
  // ---- simulate and learn
  const ll W=1<<22; vector<unsigned char> tape(W,0); // boundary i = left edge of cell i
  vector<ull> histv((size_t)W*(D+1),0); // [0]=current, [1..D] previous epochs
  auto H=[&](ll b,int j)->ull&{ return histv[(size_t)b*(D+1)+j]; };
  ll p=W/2, lo=p, hi=p, mn=p, mx=p; int st=0; bool armed=false; ll epochs=0;
  int XA=getenv("XA")?atoi(getenv("XA")):0, XB=getenv("XB")?atoi(getenv("XB")):0, XP=getenv("XP")?atoi(getenv("XP")):0;
  vector<ull> tag((XA||XB||XP)?W:0,0);
  vector<ull> tmp(D+2);
  auto labelOf=[&](ll b){ for(int j=0;j<=D;j++) tmp[j]=H(b,j); tmp[D+1]=tag.empty()?0:tag[b]; return lab(tmp); };
  int L0=lab(vector<ull>(D+2,0));
  auto addEdge=[&](ll i){ // cell i, requires i>=p
    if(i<p) return; ull a=labelOf(i+1), c=labelOf(i); ull k=(a<<33)|((ull)tape[i]<<32)|c; edges.insert(k); };
  edges.insert(((ull)L0<<33)|(ull)L0);
  for(ll t=0;t<T;t++){
    int r=tape[p]; if(Tn[st][r]<0){ printf("%s HALTS at step %lld\n",M.c_str(),t+1); return 0; }
    tape[p]=Tw[st][r]; int d=Td[st][r]; int q=Tn[st][r];
    ll b = d>0? p+1 : p; // boundary crossed
    H(b,0)=hext(H(b,0), q*2+(d>0), K);
    p+=d; st=q;
    if(p<2||p>=W-2){ printf("%s TAPE-OVERFLOW\n",M.c_str()); return 0; }
    if(p<mn) mn=p; if(p>mx) mx=p;
    bool ep=false;
    if(p<lo){ lo=p; if(E==1 && armed) ep=true; }
    if(p>hi){ hi=p; if(E==0 && armed) ep=true; }
    if(E==1 && p>lo+G) armed=true; if(E==0 && p<hi-G) armed=true;
    if(ep){ armed=false; epochs++;
      for(ll c=lo;c<=hi+1;c++){ for(int j=D;j>=1;j--) H(c,j)=H(c,j-1); H(c,0)=0; }
      if(!tag.empty()) for(ll c=lo-XB;c<=hi+1+XA;c++){ ull h=0; for(int j=0;j<XA;j++) h=h*1000003ULL+tape[c+j]; for(int j=1;j<=XB;j++) h=h*998244353ULL+tape[c-j]; tag[c]=h; }
      if(XP){ ull h=0; for(ll c=hi+1;c>=lo-XB;c--){ if(hi+1-c<XP){ h=h*1000033ULL+tape[c]+1; tag[c]=h; } } }
      for(ll c=p;c<=hi+1;c++) addEdge(c);
    } else { addEdge(p); addEdge(p+1); }
  }
  // build NFA
  int NL=labv.size(); nfa[0].assign(NL,{}); nfa[1].assign(NL,{});
  for(ull k:edges){ int a=k>>33, bb=(k>>32)&1, c=k&0xffffffffULL; nfa[bb][a].push_back(c); }
  fprintf(stderr,"labels %d edges %zu epochs %lld width %lld\n",NL,edges.size(),epochs,hi-lo+1);

  // ---- lazy subset DFA
  unordered_map<vector<int>,int,VH> sid; vector<vector<int>> sets; vector<array<int,2>> dt;
  auto getset=[&](vector<int> v){ sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end());
    auto it=sid.find(v); if(it!=sid.end()) return it->second; int id=sets.size(); sid[v]=id; sets.push_back(v); dt.push_back({-1,-1}); return id; };
  auto adv=[&](const vector<int>&s,int b){ vector<int> o; for(int x:s) for(int y:nfa[b][x]) o.push_back(y); sort(o.begin(),o.end()); o.erase(unique(o.begin(),o.end()),o.end()); return o; };
  // start: iterate blanks from {L0} to a fixpoint
  vector<int> s={L0}; int it=0;
  while(true){ vector<int> n=adv(s,0); if(n==s) break; s=n; if(++it>100000){ printf("%s NOZEROFIX\n",M.c_str()); return 0; } }
  getset(s); // id 0
  const int MAXD=2000000;
  bool TEST=getenv("DFATEST")!=nullptr; vector<ull> tv={0}; unordered_map<ull,int> tid={{0,0}};
  auto delta=[&](int r,int b)->int{ if(dt[r][b]>=0) return dt[r][b];
    if(TEST){ ull v=testdfa(tv[r],b); auto it=tid.find(v); int y; if(it!=tid.end()) y=it->second; else { y=tv.size(); tid[v]=y; tv.push_back(v); dt.push_back({-1,-1}); sets.push_back({}); } dt[r][b]=y; return y; } int y=getset(adv(sets[r],b)); dt[r][b]=y; return y; };

  FarTM ftm=far_parse(M,mir); ll cnt=1;
  auto dl=[&](ll r,int b)->ll{ ll y=delta((int)r,b); cnt=sets.size(); return y; };
  FarResult R=far_closure(ftm,dl,200000000LL,MAXD,&cnt);
  { int ne=-1; for(size_t i=0;i<sets.size();i++) if(sets[i].empty()) ne=i; fprintf(stderr,"emptyset state %d\n",ne); }
  if(getenv("FARTRACE")){ // shortest witness word (head side first) for each DFA state
    vector<string> wit(sets.size()); vector<int> seen(sets.size(),0); deque<int> dq={0}; seen[0]=1;
    while(!dq.empty()){ int r=dq.front(); dq.pop_front(); for(int bb=0;bb<2;bb++){ int y=dt[r][bb]; if(y>=0 && !seen[y]){ seen[y]=1; wit[y]=string(1,'0'+bb)+wit[r]; dq.push_back(y);} } }
    for(size_t i=0;i<sets.size() && i<400;i++) fprintf(stderr,"state %zu: %s |set|=%zu\n",i,wit[i].c_str(),sets[i].size());
  }
  if(R.status){ printf("%s FAIL %s labels=%d dfa=%zu events=%lld\n",M.c_str(),R.status==1?"halt":"limit",NL,sets.size(),R.events); return 0; }
  size_t evsz=R.events;
  printf("%s CLOSED labels=%d dfa=%zu events=%zu mirror=%d E=%d D=%d K=%d\n",M.c_str(),NL,sets.size(),evsz,mir,E,D,K);
  if(out.size()){
    FILE*f=fopen((out+".dfa").c_str(),"w"); fprintf(f,"%zu\n",sets.size());
    for(size_t i=0;i<sets.size();i++) fprintf(f,"%d %d\n",dt[i][0],dt[i][1]); fclose(f);
  }
  return 0;
}
