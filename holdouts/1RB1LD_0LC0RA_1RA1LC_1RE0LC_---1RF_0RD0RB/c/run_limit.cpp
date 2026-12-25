// Can a run of LIMIT ones ever be written? Backward search, for 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB. It did not end for any limit tried
// (README, "Do the runs stay short?").
// Start with the patterns "one run of LIMIT or more". For each pattern list every stretch of runs from which one pass writes it (the pass
// enters from the left in any mode, or starts at an empty run). Forbid that stretch, or a shorter piece of it that never occurs although
// chance would give it at least TH times (environment, default 1000). A guess that turns out to be reachable is taken back. If the list
// ends (CLOSED), no pass writes a forbidden pattern on a tape that has none. The starting tape must then be checked against the list OUT.
//   g++ -O2 -o run_patterns run_patterns.cpp && ./run_patterns 400000 1 ct counts
//   g++ -O2 -o run_limit run_limit.cpp && ./run_limit 22 1 60000 ct out.txt      (CONTEXT: runs of extra left context; V=1 shows progress)
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <set>
#include <unordered_set>
#include <map>
#include <unordered_map>
#include <deque>
#include <fstream>
#include <sstream>
#include <algorithm>
using namespace std; typedef vector<int> V;
static int LIM,MLEN; static const int UNK=1000; static unordered_map<string,double> smp[7]; static double TH=1000,NT=0;
static double cnt(const string&w){ if(w.empty()) return NT; auto it=smp[w.size()].find(w); return it==smp[w.size()].end()?0:it->second; }
static bool insample(const V&u){ string s(u.begin(),u.end()); if(s.size()<2) s=s; int m=min<int>(6,s.size()); if(m<2) return true; for(size_t i=0;i+m<=s.size();i++) if(!smp[m].count(s.substr(i,m))) return false; return true; }
struct St{ V in; V out; vector<int> birth; int p,e,pb; };
static set<V> res; static V W; static int D; static bool SEED;
static set<V> P; static int maxlen=1; static unordered_set<string> PS; static V tmpv;
static bool forbsuf(const V&u){ string t(u.begin(),u.end()); for(size_t l=1;l<=t.size()&&l<=(size_t)maxlen;l++) if(PS.count(t.substr(t.size()-l))) return true; return false; }
static bool forb(const V&v){ string t(v.begin(),v.end()); for(size_t i=0;i<t.size();i++) for(size_t l=1;l<=t.size()-i&&l<=(size_t)maxlen;l++) if(PS.count(t.substr(i,l))) return true; return false; }
static long nodes=0;
// is there an alignment start j with birth==D (or in a copied prefix) such that outputs agree with W so far; full if W covered
static int fit(const St&s,int at){ // at: index of next run to read
 int best=0; int n=s.out.size(); for(int j=0;j<n;j++) if(s.birth[j]==D||s.birth[j]==-1&&j==0){ bool ok=true; int l=0; for(;l<(int)W.size()&&j+l<n;l++) if(s.out[j+l]!=W[l]){ok=false;break;} if(!ok) continue; if(l==(int)W.size()) return 2; best=1; }
 if(s.pb==D) best=max(best,1); if(at<=D) best=1; return best; }
static void ended(const St&s,int used){ // out complete incl p; the rest of the tape is copied
 int n=s.out.size(); for(int j=0;j<n;j++) if(s.birth[j]==D||s.birth[j]==-1&&j==0){ bool ok=true; int l=0; for(;l<(int)W.size()&&j+l<n;l++) if(s.out[j+l]!=W[l]){ok=false;break;} if(!ok) continue; V u=s.in; for(;l<(int)W.size();l++) u.push_back(W[l]); res.insert(u); } }
static void rec(const St&s,int idx){ nodes++; for(int r=1;r<LIM;r++){ St t=s; t.in.push_back(r); int k=r-s.e; t.e=0; bool dead=false,end=false;
  auto pu=[&](int v,int nb){ t.out.push_back(v>=UNK?-1:v); t.birth.push_back(t.pb); t.pb=nb; };
  // pop is delayed: keep the pushed value until known
  while(k>=3){ int v=t.p>=UNK?UNK:t.p+2; k-=3; if(k==0){ // last chunk pushed then popped: p=v+2, birth kept
      t.p=v>=UNK?UNK:v+2; if(false){} k=-1; break; } pu(v,idx); t.p=0; }
  if(k==-1){} else if(k==0){ // only possible when no chunk was read: e=1,r=1
     if(t.p==0) dead=true; else { pu(t.p,idx); end=true; } }
  else if(k==1){ pu(t.p,idx); t.p=1; } else if(k==2){ t.p= t.p>=UNK?UNK:t.p+4; t.e=1; }
  if(dead) continue; if(end){ ended(t,0); continue; }
  if(t.p<UNK&&t.p>=LIM+10) continue;
  int f=fit(t,idx+1); if(f==2){ res.insert(t.in); continue; } if(f==0) continue; if(forbsuf(t.in)) continue; if(t.in.size()>40){ puts("long"); continue; }
  rec(t,idx+1); } }
static void pre(const V&w,int d){ W=w; res.clear(); // pass comes from further left
 D=d; for(int e=0;e<2;e++){ St s; s.p=UNK;s.e=e;s.pb=-5; rec(s,0); }
 // pass starts at "a 0" after a copied prefix w[0..i)
 for(int i=0;i<(int)w.size();i++) for(int a=0;a<LIM;a++){ St s; for(int j=0;j<i;j++){ s.in.push_back(w[j]); s.out.push_back(w[j]); s.birth.push_back(-1);} s.in.push_back(a); s.in.push_back(0); s.p=a+2; s.e=0; s.pb= i==0? D:-7; if(i==0){ s.pb=-1; } D=-9; rec(s,0); D=d; } }
int main(int c,char**v){ if(c<6){ puts("usage: run_limit LIMIT CONTEXT PATTERNS COUNTS OUT"); return 1; } LIM=atoi(v[1]); if(getenv("TH")) TH=atof(getenv("TH")); int MD=atoi(v[2]); size_t MP=atol(v[3]); for(int m=1;m<=6;m++){ ifstream f(string(v[4])+to_string(m)); string l; while(getline(f,l)){ istringstream q(l); int z; double n; q>>n; string w; while(q>>z) w+=(char)z; smp[m][w]=n; if(m==1) NT+=n;} }
 set<V> allowed; MLEN=c>5?atoi(v[5]):6;
 auto small=[&](const V&u){ for(int l=2;l<=(int)u.size();l++) for(size_t i=0;i+l<=u.size();i++){ V f(u.begin()+i,u.begin()+i+l); if(l>6||allowed.count(f)) continue; string g(f.begin(),f.end()); if(cnt(g)>0) continue; double den=cnt(g.substr(1,l-2)); if(den>0&&cnt(g.substr(0,l-1))*cnt(g.substr(1))/den>=TH) return f; } if(insample(u)||allowed.count(u)) return V(); return u; };
 auto ins=[&](const V&u){ P.insert(u); PS.insert(string(u.begin(),u.end())); maxlen=max(maxlen,(int)u.size()); };
 for(int x=LIM;x<LIM+14;x++) ins({x}); map<int,int> usedD; long tot=0;
 for(int pass=1;;pass++){ deque<V> Q(P.begin(),P.end()); long changes=0; usedD.clear();
  while(!Q.empty()){ V w=Q.front();Q.pop_front(); if(!P.count(w)) continue; tot++; bool okd=false; vector<V> add; V hit; int d=0; for(;d<=MD;d++){ pre(w,d); add.clear(); bool bad=false; for(auto&u:res) if(!forb(u)){ V f=small(u); if(f.empty()){ bad=true; hit=u; break; } add.push_back(f);} if(!bad){okd=true;break;} }
   if(!okd){ if(w.size()==1){ printf("letter %d reachable from",w[0]); for(int x:hit)printf(" %d",x); puts(""); return 0; } allowed.insert(w); P.erase(w); PS.erase(string(w.begin(),w.end())); changes++; if(allowed.size()%200==1){ printf(" allow %zu:",allowed.size()); for(int x:w)printf(" %d",x); printf("  from"); for(int x:hit)printf(" %d",x); printf(" | patterns %zu open %zu\n",P.size(),Q.size()); fflush(stdout);} continue; }
   usedD[d]++; if(getenv("V")&&add.size()&&w.size()>4&&tot%50==0){ printf("  w"); for(int x:w)printf(" %d",x); printf(" <-"); for(int x:add[0])printf(" %d",x); printf(" of %zu | P %zu Q %zu allowed %zu\n",add.size(),P.size(),Q.size(),allowed.size()); fflush(stdout);} sort(add.begin(),add.end(),[](const V&a,const V&b){return a.size()<b.size();}); for(auto&u:add) if(!forb(u)){ ins(u); Q.push_back(u); changes++; } if(P.size()>MP){ puts("too many"); return 0; } }
  map<int,int> L; for(auto&u:P)L[u.size()]++; printf("pass %d: changes %ld patterns %zu, allowed %zu, by length:",pass,changes,P.size(),allowed.size()); for(auto&x:L)printf(" %d:%d",x.first,x.second); printf("; left context:"); for(auto&x:usedD)printf(" %d:%d",x.first,x.second); puts(""); fflush(stdout);
  if(!changes){ puts("CLOSED"); FILE*f=fopen(c>5?v[5]:"closed.txt","w"); for(auto&u:P){ for(int x:u)fprintf(f,"%d ",x); fputs("\n",f);} return 0; } } }
