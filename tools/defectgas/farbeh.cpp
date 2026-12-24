// farbeh: FAR closure (tools/far/farclosure.h) whose edge-side automaton is learned from behaviour.
// A DFA state stands for a representative word u (the edge side from its first 1 to the cell next to the boundary).
// Its key is the depth-DEPTH behaviour tree of u: for each state in which the head can enter u from the other side,
// what happens (halt, no exit within CAP steps, or exit state and the tree of the rewritten word), plus the last NW cells.
// delta(r,b) = state of key(rep(r)+b).  Any delta is sound for FAR; this one only decides how precise the closure is.
// farbeh: plus L*-style refinement: experiments (suffix words) are added until successors of merged words agree.
// usage: farbeh MACHINE EDGE(L|R) DEPTH NW CAP [maxEvents] [maxDfa] [rounds]
#include "../far/farclosure.h"
using namespace std;
int W[6][2],D[6][2],S[6][2],H[6][2]; long long CAP; int DEPTH,NW;
// original-orientation machine with edge on the left (mirror if edge R)
// enter word u at its last cell in state s. returns 0 halt, 1 timeout, 2 exit (state es, u rewritten, leading zeros stripped)
int enter(string&u,int s,int&es){ static vector<unsigned char> t; long n=u.size(); long pad=4096; t.assign(n+pad,0); for(long i=0;i<n;i++)t[pad+i]=u[i]-'0'; long p=pad+n-1; long lo=p;
  for(long long k=0;k<CAP;k++){ int r=t[p]; if(H[s][r])return 0; t[p]=W[s][r]; int d=D[s][r]; s=S[s][r]; p+=d; if(p<lo)lo=p; if(p>=pad+n){ es=s; long a=lo; while(a<pad+n&&!t[a])a++; u.clear(); for(long i=a;i<pad+n;i++)u+=char('0'+t[i]); return 2; } if(p<8)return 1; }
  return 1; }
vector<int> ent; map<vector<long long>,long long> intern; unordered_map<string,long long> memo[40];
long long tree(const string&u,int d){ if(d==0)return 0; auto it=memo[d].find(u); if(it!=memo[d].end())return it->second;
  vector<long long> key; key.push_back(d);
  if(u.empty()){ key.push_back(-7); } // blank edge side: distinct class, entry handled by the closure itself (retL)
  for(int s:ent){ string v=u; int es=0; int r= u.empty()? 3 : enter(v,s,es); if(r==0)key.push_back(-1); else if(r==1)key.push_back(-2); else if(r==3){ key.push_back(-3);} else { key.push_back(es); key.push_back(tree(v,d-1)); } }
  auto jt=intern.find(key); long long id; if(jt!=intern.end())id=jt->second; else { id=intern.size()+1; intern[key]=id; }
  memo[d][u]=id; return id; }
int main(int argc,char**argv){ string m=argv[1]; bool edgeL=argv[2][0]=='L'; DEPTH=atoi(argv[3]); NW=atoi(argv[4]); CAP=(long long)atof(argv[5]); long long maxE=argc>6?(long long)atof(argv[6]):200000000; long long maxD=argc>7?(long long)atof(argv[7]):2000000;
  FarTM tm; tm.ns=6; for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;tm.n[i][r]=-1;tm.w[i][r]=0;tm.d[i][r]=1;continue;} H[i][r]=0; W[i][r]=t[0]-'0'; D[i][r]=(t[1]=='R'?1:-1)*(edgeL?1:-1); S[i][r]=t[2]-'A';
    tm.w[i][r]=W[i][r]; tm.d[i][r]=-D[i][r]; tm.n[i][r]=S[i][r]; }
  { set<int> e; for(int i=0;i<6;i++)for(int r=0;r<2;r++) if(!H[i][r]&&D[i][r]<0) e.insert(S[i][r]); ent.assign(e.begin(),e.end()); }
  vector<string> EXP; int rounds=argc>8?atoi(argv[8]):30;
  for(int round=0;round<rounds;round++){
  vector<string> rep; vector<vector<string>> alt; map<pair<vector<long long>,string>,long long> id; rep.push_back(""); alt.push_back({}); long long cnt=1; size_t maxlen=0;
  auto keyOf=[&](const string&u){ vector<long long> k; k.push_back(tree(u,DEPTH)); for(auto&v:EXP)k.push_back(tree(u+v,DEPTH)); string win=u.size()>(size_t)NW?u.substr(u.size()-NW):u; return make_pair(k,win); };
  auto delta=[&](long long r,long long b)->long long{ if(r==0&&b==0)return 0; string u=rep[r]+char('0'+b);
    auto k=keyOf(u); auto it=id.find(k); if(it!=id.end()){ auto&al=alt[it->second]; if(al.size()<4&&u!=rep[it->second]&&find(al.begin(),al.end(),u)==al.end())al.push_back(u); return it->second; }
    id[k]=cnt; rep.push_back(u); alt.push_back({}); maxlen=max(maxlen,u.size()); return cnt++; };
  FarResult R=far_closure(tm,delta,maxE,maxD,&cnt);
  printf("round %d, %zu experiments: status %d, %lld events, %lld DFA states, longest representative %zu\n",round,EXP.size(),R.status,R.events,cnt,maxlen); fflush(stdout);
  if(R.status==0){ puts("CLOSED"); if(getenv("DUMP")){ FILE*f=fopen(getenv("DUMP"),"w"); for(auto&v:EXP)fprintf(f,"E %s\n",v.c_str()); for(size_t i=0;i<rep.size();i++)fprintf(f,"%zu %s\n",i,rep[i].c_str()); fclose(f);} return 0; }
  // consistency: successors of merged words must agree
  set<string> add; size_t nst=rep.size();
  for(size_t s2=1;s2<nst&&add.size()<(size_t)(getenv("MAXADD")?atoi(getenv("MAXADD")):8);s2++) for(auto&a:alt[s2]) for(int b=0;b<2;b++){ string x=rep[s2]+char('0'+b), y=a+char('0'+b); auto kx=keyOf(x), ky=keyOf(y); if(kx==ky)continue;
      string e; if(kx.first[0]!=ky.first[0]) e=string(1,char('0'+b)); else { for(size_t i=0;i<EXP.size();i++) if(kx.first[i+1]!=ky.first[i+1]){ e=string(1,char('0'+b))+EXP[i]; break; } if(e.empty()) continue; }
      add.insert(e); }
  if(add.empty()){ puts("consistent on the sample but not closed"); return 1; }
  for(auto&e:add) if(find(EXP.begin(),EXP.end(),e)==EXP.end()) EXP.push_back(e);
  }
  return 2;
}
