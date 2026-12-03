// ktfar: FAR certificates from a DFA learned by k-tails state merging.  Every right tape of the run from blank tape
// (read from the blank far end to the head cell, leading blanks dropped) is inserted into a prefix tree; a node also
// records whether some configuration ended there (head cell) and the machine states seen there.  Nodes are merged
// when their subtrees agree to depth k (the classic k-tails rule); the merged classes with all their tree edges form
// an NFA whose lazy subset construction is the DFA given to busycoq's FAR closure (farclosure.h).
// usage: ktfar MACHINE STEPS [k=8] [mirror=0] [skip=0: drop configurations before this step] [out.dfa]
#include "farclosure.h"
using namespace std;
typedef long long ll; typedef unsigned long long ull;
int main(int argc,char**argv){
  string M=argv[1]; ll T=atoll(argv[2]); int K=argc>3?atoi(argv[3]):8; int mir=argc>4?atoi(argv[4]):0; ll skip=argc>5?atoll(argv[5]):0;
  string out=argc>6?argv[6]:"";
  FarTM tm=far_parse(M,mir);
  // prefix tree: node 0 = root (all blank so far)
  vector<array<int,2>> ch(1,{-1,-1}); vector<unsigned char> endf(1,0);
  auto child=[&](int u,int b){ if(u==0 && b==0) return 0; int v=ch[u][b]; if(v>=0) return v; v=ch.size(); ch[u][b]=v; ch.push_back({-1,-1}); endf.push_back(0); return v; };
  const ll W=1<<22; vector<unsigned char> tape(W,0); vector<int> node(W,0);
  ll p=W/2; int st=0;
  for(ll t=0;t<T;t++){
    int r=tape[p]; if(tm.n[st][r]<0){ printf("%s HALTS %lld\n",M.c_str(),t+1); return 0; }
    tape[p]=tm.w[st][r]; int d=tm.d[st][r]; st=tm.n[st][r];
    if(d<0){ node[p]=child(node[p+1],tape[p]); p--; node[p]=child(node[p+1],tape[p]); } else p++;
    if(p<2||p>=W-2){ printf("%s TAPE\n",M.c_str()); return 0; }
    if(t>=skip) endf[node[p]]=1;
  }
  ll N=ch.size();
  // k-tails signature, depth by depth: sig_0 = end flag; sig_j(u) = H(end, sig_{j-1}(c0) or none, sig_{j-1}(c1) or none)
  vector<ull> sig(N), nsig(N);
  for(ll u=0;u<N;u++) sig[u]=endf[u]?2:1;
  for(int j=1;j<=K;j++){
    for(ll u=0;u<N;u++){ ull h=endf[u]?0x51ULL:0x77ULL; for(int b=0;b<2;b++){ int v=(u==0&&b==0)?0:ch[u][b]; ull x= v<0? 0x9999ULL : sig[v]; h=(h^(x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2)))*0xff51afd7ed558ccdULL; } nsig[u]=h; }
    swap(sig,nsig);
  }
  unordered_map<ull,int> cid; vector<int> cls(N);
  for(ll u=0;u<N;u++){ auto it=cid.find(sig[u]); if(it==cid.end()){ int id=cid.size(); cid[sig[u]]=id; cls[u]=id; } else cls[u]=it->second; }
  int NC=cid.size();
  vector<vector<int>> nfa[2]; nfa[0].assign(NC,{}); nfa[1].assign(NC,{});
  for(ll u=0;u<N;u++) for(int b=0;b<2;b++){ int v=(u==0&&b==0)?0:ch[u][b]; if(v>=0) nfa[b][cls[u]].push_back(cls[v]); }
  for(int b=0;b<2;b++) for(auto&v:nfa[b]){ sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end()); }
  fprintf(stderr,"tree %lld classes %d\n",N,NC);
  struct VH { size_t operator()(const vector<int>&v) const { size_t h=1469598103934665603ULL; for(int x:v){ h^=x; h*=1099511628211ULL;} return h; } };
  unordered_map<vector<int>,int,VH> sid; vector<vector<int>> sets; vector<array<ll,2>> dt;
  auto getset=[&](vector<int> v){ sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end());
    auto it=sid.find(v); if(it!=sid.end()) return it->second; int id=sets.size(); sid[v]=id; sets.push_back(v); dt.push_back({-1,-1}); return id; };
  auto adv=[&](const vector<int>&s,int b){ vector<int> o; for(int x:s) for(int y:nfa[b][x]) o.push_back(y); sort(o.begin(),o.end()); o.erase(unique(o.begin(),o.end()),o.end()); return o; };
  vector<int> s0={cls[0]}; int it=0; while(true){ auto n=adv(s0,0); if(n==s0) break; s0=n; if(++it>100000){ printf("%s NOZEROFIX\n",M.c_str()); return 0; } }
  getset(s0); ll cnt=1;
  auto delta=[&](ll r,int b)->ll{ if(dt[r][b]>=0) return dt[r][b]; int y=getset(adv(sets[r],b)); dt[r][b]=y; cnt=sets.size(); return y; };
  FarResult R=far_closure(tm,delta,300000000LL,2000000,&cnt);
  int ne=-1; for(size_t i=0;i<sets.size();i++) if(sets[i].empty()) ne=i;
  const char* stn[]={"CLOSED","FAIL-halt","FAIL-limit"};
  printf("%s %s k=%d mirror=%d steps=%lld skip=%lld tree=%lld classes=%d dfa=%zu events=%lld empty=%d\n",M.c_str(),stn[R.status],K,mir,T,skip,N,NC,sets.size(),R.events,ne);
  if(R.status==0 && out.size()){ FILE*f=fopen(out.c_str(),"w"); fprintf(f,"%s %d %zu\n",M.c_str(),mir,sets.size());
    for(size_t i=0;i<sets.size();i++) fprintf(f,"%lld %lld\n",dt[i][0],dt[i][1]); fclose(f); }
  return 0;
}
