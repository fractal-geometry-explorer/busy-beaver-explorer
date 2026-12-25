// Finds a list of forbidden run patterns that no pass can write, starting from "a run of LIMIT or more ones", for
// 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB (README, "The runs stay below 22"). run_limit_check.cpp checks a list on its own.
//
// Each round takes every pattern on the list and looks for all stretches of runs that avoid the list and from which one pass writes it. Such a
// stretch has to be excluded as well. Its shortest piece that never occurs, although chance would give it at least 100 times, is put on
// the list. If there is no such piece the pattern can be written after all: it is withdrawn for good. The pieces have at most LEN
// runs, so the search ends.
//   g++ -O2 -o run_patterns run_patterns.cpp && ./run_patterns 400000 1 ct counts        (about one minute)
//   ./snap 8000000 3000 | cut -d' ' -f3- > tape.txt                                      (c/snap.c; one tape of the machine itself)
//   g++ -O2 -o run_limit run_limit.cpp && ./run_limit 22 4 ct tape.txt list.txt
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <set>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <fstream>
#include <sstream>
#include <algorithm>
using namespace std; typedef string S; // a stretch of runs, one char for the length of each run
static const double CHANCE=100; static int LIM,LEN;
static unordered_map<S,double> seen[7]; static double total=0; static set<S> withdrawn, listed; static size_t longest=1;
static double count(const S&w){ if(w.empty()) return total; auto i=seen[w.size()].find(w); return i==seen[w.size()].end()?0:i->second; }
static bool ends_forbidden(const S&u){ for(size_t l=1;l<=u.size()&&l<=longest;l++) if(listed.count(u.substr(u.size()-l))) return true; return false; }
// the piece of u to forbid; if none is significant, the least expected one that never occurs; empty if every piece occurs or is withdrawn
static S piece(const S&u){ S best; double most=-1;
 for(int l=2;l<=LEN;l++) for(size_t i=0;i+l<=u.size();i++){ S w=u.substr(i,l); if(count(w)>0||withdrawn.count(w)) continue;
  double middle=count(w.substr(1,l-2)), expect= middle>0? count(w.substr(0,l-1))*count(w.substr(1))/middle : 0;
  if(expect>=CHANCE) return w; if(expect>most){ most=expect; best=w; } }
 return best; }
// mode COPY: left of the pass; START: the pass starts at "a 0"; PASS: p ones pending (-1 unknown), e = 1 if the first one of the next run is used;
// REST: the pass has ended and the rest is copied. fresh: the pending run may be the first run of W. m: how much of W is written (bit set)
enum {COPY,START,PASS,REST};
struct State{ int from,run,mode,p,e; bool fresh; int m; };
// all ways to write W; false (and the stretch in "how") if one of them has to be admitted
static bool search(const S&W,set<S>&add,S&how){ int n=W.size(),ALL=1<<n; vector<State> q; unordered_set<S> known; vector<S> fresh_add;
 auto path=[&](int i){ S u; for(;i>=0;i=q[i].from) if(q[i].run>=0) u+=(char)q[i].run; reverse(u.begin(),u.end()); return u; };
 auto push=[&](int from,int run,int mode,int p,int e,bool fresh,int m){ q.push_back({from,run,mode,p,e,fresh,m}); S u=path(q.size()-1); if(run>=0&&ends_forbidden(u)){ q.pop_back(); return; }
  S k{(char)mode,(char)p,(char)e,(char)fresh,(char)m}; k+= u.size()>longest-1? u.substr(u.size()-(longest-1)) : "|"+u; if(!known.insert(k).second) q.pop_back(); };
 auto write=[&](int m,int run,bool first){ int r=0; for(int j=1;j<n;j++) if(m>>j&1&&W[j]==run) r|=2<<j; if(first&&W[0]==run) r|=2; return r; };
 bool ok=true; auto written=[&](int from,int run){ S u=path(from)+(char)run; if(ends_forbidden(u)) return; for(auto&w:fresh_add) if(u.find(w)!=S::npos) return;
  S w=piece(u); if(w.empty()){ ok=false; how=u; } else fresh_add.push_back(w); };
 for(int e=0;e<2;e++) push(-1,-1,PASS,-1,e,false,0);
 push(-1,-1,COPY,0,0,true,0);
 for(size_t h=0;h<q.size()&&ok;h++){ State x=q[h];
  if(x.mode==START){ push(h,0,PASS,x.p,0,x.fresh,x.m); continue; }
  for(int r= x.mode==COPY?0:1; r<LIM&&ok; r++){
   if(x.mode!=PASS){ if(x.mode==COPY) push(h,r,START,r+2,0,x.fresh,x.m); int m=write(x.m,r,x.fresh); if(m&ALL) written(h,r); else if(m) push(h,r,x.mode,0,0,false,m); continue; }
   int k=r-x.e,p=x.p,m=x.m,e=0; bool fresh=x.fresh,done=false,end=false; bool first= x.from<0; // the run in which the first run of W starts
   auto out=[&](int y){ m=write(m,y,fresh); fresh=first; if(m&ALL) done=true; };
   for(;k>3&&!done;k-=3){ out(p<0?-1:p+2); p=0; }
   if(!done){ if(k==3) p= p<0?-1:p+4; else if(k==2){ p= p<0?-1:p+4; e=1; } else if(k==1){ out(p); p=1; } else { if(p==0) continue; out(p); end=true; } }
   if(done){ written(h,r); continue; } if(!m&&(end||!fresh)) continue;
   if(end) push(h,r,REST,0,0,false,m); else push(h,r,PASS,min(p,60),e,fresh,m); } }
 if(ok) add.insert(fresh_add.begin(),fresh_add.end()); return ok; }
int main(int c,char**v){ if(c<6){ puts("usage: run_limit LIMIT LEN COUNTS TAPE OUT"); return 1; } LIM=atoi(v[1]); LEN=min(6,atoi(v[2]));
 for(int l=1;l<=6;l++){ ifstream f(S(v[3])+to_string(l)); S line; while(getline(f,line)){ istringstream q(line); double n; int x; q>>n; S w; while(q>>x) w+=(char)x; seen[l][w]=n; if(l==1) total+=n; } if(seen[l].empty()){ puts("no counts"); return 1; } }
 { ifstream f(v[4]); S line; while(getline(f,line)){ istringstream q(line); S x,t(8,0); while(q>>x) t+=(char)(x=="."?0:atoi(x.c_str())); t+=S(8,1); // blank cells on the left are empty runs, on the right the tail
   for(int l=1;l<=6;l++) for(size_t i=0;i+l<=t.size();i++) seen[l][t.substr(i,l)]+=1; } }
 for(int x=LIM;x<=62;x++) listed.insert(S(1,(char)x));
 for(int round=1;;round++){ longest=1; for(auto&w:listed) longest=max(longest,w.size()); set<S> add; vector<S> drop; S how;
  for(auto&w:listed) if(!search(w,add,how)){ if(w.size()==1){ printf("a run of %d can be written from",w[0]); for(char x:how) printf(" %d",x); puts(""); return 1; } drop.push_back(w); }
  for(auto&w:drop){ withdrawn.insert(w); listed.erase(w); } size_t before=listed.size(); for(auto&w:add) if(!withdrawn.count(w)) listed.insert(w);
  if(round%10==1) printf("round %d: %zu patterns, %zu withdrawn so far\n",round,listed.size(),withdrawn.size());
  if(drop.empty()&&listed.size()==before&&add.empty()){ FILE*f=fopen(v[5],"w"); for(auto&w:listed) if(w.size()>1){ for(size_t i=0;i<w.size();i++) fprintf(f,i?" %d":"%d",w[i]); fputs("\n",f); } fclose(f); printf("closed after %d rounds: %zu patterns\n",round,listed.size()-(63-LIM)); return 0; } } }
