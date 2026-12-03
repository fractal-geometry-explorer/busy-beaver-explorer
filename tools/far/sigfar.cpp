// sigfar: FAR with a behavioural DFA.  The state of the right tape (from the head cell to the blank far end) is the
// class of its depth-d signature: for every machine state q, run the machine with the head entering the word's first
// cell in state q, until it steps off the word's left edge (or halts, or exceeds a step limit); record the exit state
// and, recursively, the depth-(d-1) signature of the rewritten word.  Two words with equal infinite-depth signatures
// cannot be told apart by anything left of them, and that relation is a congruence, so a finite set of classes that
// is closed gives an exact FAR certificate.  Depth d is a truncation: a merge can be wrong, and then the closure
// fails.  The DFA is computed lazily from representatives: delta(c, b) = class(b . rep(c)).  The closure is the one
// in farclosure.h (busycoq's FAR).  On success the explicit table is written for the Coq generator.
// usage: sigfar MACHINE [d=3] [mirror=0|1] [limit=200000] [maxdfa=20000] [out.dfa]
#include "farclosure.h"
using namespace std;
typedef long long ll;
FarTM tm_;
int DEPTH; ll LIMIT;
unordered_map<string,int> nodeId; vector<string> nodes;
int intern(const string&s){ auto it=nodeId.find(s); if(it!=nodeId.end()) return it->second; int id=nodes.size(); nodeId[s]=id; nodes.push_back(s); return id; }
unordered_map<string,int> memo[16];
ll simSteps=0;
static void trim(string&x){ while(!x.empty() && x.back()==0) x.pop_back(); }
int sig(const string& X, int d){
  if(d==0) return 0;
  auto it=memo[d].find(X); if(it!=memo[d].end()) return it->second;
  string key; key.reserve(tm_.ns*5);
  for(int q0=0;q0<tm_.ns;q0++){
    string t=X; ll p=0; int q=q0; int res=-1; ll s=0; ll lim=LIMIT;
    while(true){
      if(p>=(ll)t.size()) t.push_back(0);
      int r=t[p]; if(tm_.n[q][r]<0){ res=-2; break; }
      t[p]=tm_.w[q][r]; p+=tm_.d[q][r]; q=tm_.n[q][r];
      if(p<0){ res=q; break; }
      if(++s>lim){ res=-3; break; }
    }
    simSteps+=s;
    int child=0;
    if(res>=0){ trim(t); child=sig(t,d-1); }
    char buf[16]; int n=snprintf(buf,sizeof buf,"%d:%d,",res,child); key.append(buf,n);
  }
  int id=intern(key); memo[d][X]=id; return id;
}
int main(int argc,char**argv){
  string M=argv[1]; DEPTH=argc>2?atoi(argv[2]):3; int mir=argc>3?atoi(argv[3]):0; LIMIT=argc>4?atoll(argv[4]):200000;
  ll maxdfa=argc>5?atoll(argv[5]):20000; string out=argc>6?argv[6]:"";
  tm_=far_parse(M,mir);
  vector<string> rep; unordered_map<int,int> cls; vector<array<int,2>> dt;
  auto getc=[&](const string&w){ int s=sig(w,DEPTH); auto it=cls.find(s); if(it!=cls.end()) return it->second; int id=rep.size(); cls[s]=id; rep.push_back(w); dt.push_back({-1,-1}); return id; };
  getc(string());
  ll cnt=1;
  auto delta=[&](ll r,int b)->ll{ if(dt[r][b]>=0) return dt[r][b]; string w; w.push_back((char)b); w+=rep[r]; trim(w); int y=getc(w); dt[r][b]=y; cnt=rep.size(); return y; };
  FarResult R=far_closure(tm_,delta,200000000LL,maxdfa,&cnt);
  const char* st[]={"CLOSED","FAIL-halt","FAIL-limit"};
  printf("%s %s d=%d mirror=%d dfa=%zu events=%lld maxrep=%zu sim=%lld\n",M.c_str(),st[R.status],DEPTH,mir,rep.size(),R.events,
    [&]{ size_t m=0; for(auto&x:rep) m=max(m,x.size()); return m; }(), simSteps);
  if(R.status==0 && out.size()){
    FILE*f=fopen(out.c_str(),"w"); fprintf(f,"%s %d %zu\n",M.c_str(),mir,rep.size());
    for(size_t i=0;i<rep.size();i++) fprintf(f,"%d %d\n",dt[i][0],dt[i][1]); fclose(f);
  }
  return 0;
}
