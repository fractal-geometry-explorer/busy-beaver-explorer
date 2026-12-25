// Checks a list of forbidden run patterns for 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB (README, "The runs stay below 22").
// If a tape avoids the list and has no run of LIMIT or more ones, does every pass leave such a tape? All passes over all such tapes are followed, one
// search for each pattern. The tape read so far is known only by the state of the matching automaton of the list. A pass may enter in any
// way or start at an empty run. Written apart from run_limit.cpp, which finds the list.
//   g++ -O2 -o run_limit_check run_limit_check.cpp && ./run_limit_check 22 ../run_limit_22.txt
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <set>
#include <array>
#include <fstream>
#include <sstream>
using namespace std; typedef vector<int> V;
static int LIM; static vector<V> pats; static vector<V> step_; // step_[state][run]: next state, -1 if a pattern is complete
static void automaton(){ map<V,int> id; vector<V> pre{V()}; id[V()]=0; set<V> bad;
 for(auto&w:pats) if(w.size()>1){ bad.insert(w); for(size_t l=1;l<w.size();l++){ V u(w.begin(),w.begin()+l); if(id.emplace(u,pre.size()).second) pre.push_back(u); } }
 for(auto&u:pre){ V row; for(int a=0;a<LIM;a++){ V w=u; w.push_back(a); int next=0; bool hit=false; for(size_t i=0;i<w.size();i++) if(bad.count(V(w.begin()+i,w.end()))) hit=true;
   if(!hit) while(!id.count(w)) w.erase(w.begin()); if(!hit) next=id[w]; row.push_back(hit?-1:next); } step_.push_back(row); } }
struct Node{ int from,run,mode,p,e,first,m,state; }; // mode 0: left of the pass, 1: in the pass, 2: right of its end
int main(int c,char**v){ if(c<3){ puts("usage: run_limit_check LIMIT LIST"); return 1; } LIM=atoi(v[1]); ifstream f(v[2]); string line; while(getline(f,line)){ istringstream q(line); V w; int x; while(q>>x) w.push_back(x); if(w.size()>1) pats.push_back(w); }
 size_t listed=pats.size(); automaton(); for(int x=LIM;x<=62;x++) pats.push_back({x}); // a pass adds at most 4 to a run it carries, so it cannot jump over these
 long states=0,open=0;
 for(auto&W:pats){ int n=W.size(); vector<Node> q; set<array<int,7>> known; bool ok=true;
  auto push=[&](int from,int run,int mode,int p,int e,int first,int m,int s){ if(s<0) return; if(known.insert({mode,p,e,first,m,s,0}).second) q.push_back({from,run,mode,p,e,first,m,s}); };
  auto match=[&](int m,int y,bool start){ int r=0; for(int j=0;j<n;j++) if((j?(m>>j&1):(int)start)&&W[j]==y) r|=1<<(j+1); return r; };
  push(-1,-1,1,-1,0,0,0,0); push(-1,-1,1,-1,1,0,0,0); push(-1,-1,0,0,0,1,0,0);
  for(size_t h=0;h<q.size()&&ok;h++){ Node x=q[h]; for(int r=x.mode==0?0:1;r<LIM&&ok;r++){ int s=step_[x.state][r]; if(s<0) continue; int m=x.m; bool full=false;
    if(x.mode!=1){ if(x.mode==0) push(h,r,1,r+2,0,x.first,m,step_[s][0]); // the pass starts at the empty run after r
     m=match(m,r,x.first); full=m>>n&1; if(m&&!full) push(h,r,x.mode,0,0,0,m,s); }
    else { // a pass with p ones pending reads r ones; e = 1 if it has used the first one already
     int k=r-x.e,p=x.p,e=0,first=x.first,here=x.from<0; bool end=false; auto write=[&](int y){ if(full) return; m=match(m,y,first); first=here; full=m>>n&1; };
     while(k>3){ write(p<0?-1:p+2); p=0; k-=3; }
     if(k==3) p=p<0?-1:p+4; else if(k==2){ p=p<0?-1:p+4; e=1; } else if(k==1){ write(p); p=1; } else { if(p==0) continue; write(p); end=true; }
     if(!full&&end&&m) push(h,r,2,0,0,0,m,s); if(!full&&!end&&(m||first)) push(h,r,1,min(p,60),e,first,m,s); }
    if(full){ ok=false; open++; if(open<=5){ V u{r}; for(int i=h;i>=0;i=q[i].from) if(q[i].run>=0) u.push_back(q[i].run); printf("not closed:"); for(int y:W) printf(" %d",y); printf(" can be written from"); for(size_t i=u.size();i--;) printf(" %d",u[i]); puts(""); } } } }
  states+=q.size(); }
 printf("%zu patterns, automaton with %zu states, %ld search states: %s\n",listed,step_.size(),states,open?"NOT CLOSED":"closed, no pass writes a listed pattern or a run at the limit"); return open>0; }
