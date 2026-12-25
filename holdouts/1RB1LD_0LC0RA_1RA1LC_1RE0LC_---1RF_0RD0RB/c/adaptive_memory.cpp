// The boundary game of window_game.cpp with a memory of adaptive depth, for 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB.
//
// window_game.cpp remembers the last K runs before the tail for one fixed K and finds a losing cycle for every K. Here the
// memory is a suffix tree: a case is a leaf, "the tape before the tail ends in these runs", and everything further left is
// hostile. Start with the last run only. Look for a cycle of passes that shortens the tail. If there is one, split only the
// cases on it by one more run to the left, and repeat. If no losing cycle is left, the lowest potential bounds the fall of
// the tail for every store. If the cases and the depth keep growing, no small memory of the debris is enough.
//
//   g++ -O2 -o adaptive_memory adaptive_memory.cpp && ./adaptive_memory BIG LONG SECONDS NODES [DEEP [SEA [PATTERNS]]]
//     BIG   runs of BIG or more ones are known only by their length mod 3 (a multiple of 3; 27 in the README)
//     LONG  1: such runs may occur (needed for a proof), 0: tapes with such runs are left out (a weaker opponent)
//     DEEP  0 (default): split the cases on losing cycles only; else split every case on a path that falls by DEEP copies.
//           DEEP must be above the true worst fall, or the search cannot end
//     SEA   0 (default) or c: a stretch of c or more 6s is one symbol. A pass crosses 6s unchanged and removes at most 3 at the
//           edge (checked at the start), so c to c + 3 sixes stand for every longer stretch
//     PATTERNS  file of run_patterns.cpp: tapes with a window of runs that is not listed are left out. The list is a sample, so a
//           bound found this way is evidence and not a proof
//
// (pass, finish and succ are those of window_game.cpp, except that a rewritten tape is not cut to K runs.)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <ctime>
using namespace std; typedef string S; // chars: run value; BIG+r for runs >= BIGT with residue r
static int K,BT; static const int T=14;
static inline int nm(int v){ return v>=BT? BT+((v-BT)%3+ (BT%3) ,(v%3)) : v; }   // BIG code = BT + v%3
static inline bool big(int c){return c>=BT;}
static inline int add(int c,int d){ if(big(c)) return BT+((c-BT)+d+3)%3; int v=c+d; return v>=BT? BT+v%3 : v; }
struct Out{S w;int dn;};
static vector<int> out_;
// run a pass over rest (window part + T ones). prefix already in out_. picks: runs popped from the unknown part. ret 0 ok,1 halt,2 need pick
static int pass(int st,int p,int e,const vector<int>&r,const int*picks,int np,int&used,vector<int>&full){
 used=0; size_t i=0,n=r.size(); auto at=[&](size_t q){return q<n?r[q]:0;}; vector<int>&o=out_;
 for(;;){ int k=at(i); i++; if(e){k=add(k,-1);} e=0;
  for(;;){ if(!st){ if(big(k)){ o.push_back(add(p,2));p=0; o.assign(8,2); k=k-BT; }
     while(k>=3){o.push_back(add(p,2));p=0;k-=3;}
     if(k==0){ if(!p){ int l; if(o.empty()){ if(used>=np) return 2; l=picks[used++]; } else { l=o.back();o.pop_back(); } p=add(l,2);break;} o.push_back(p); full=o; for(;i<n;i++)full.push_back(r[i]); return 0;}
     if(k==1){o.push_back(p);p=1;break;}
     if(at(i)>=1){p=add(p,4);e=1;break;} if(at(i+1)<1) return 1; o.push_back(add(p,2));p=2;i++;st=1;e=1;break; }
   else { if(k>=1){o.push_back(p);p=0;k=add(k,-1);st=0;continue;} if(at(i)>=1){p=add(p,2);e=1;st=0;break;} if(at(i+1)<1) return 1; o.push_back(p);p=2;i++;e=1;break; } } } }
static bool finish(const vector<int>&f,Out&o){ int m=f.size(); while(m>0&&f[m-1]==1)m--; o.dn=(int)f.size()-m-T; int c=0; o.w.assign(f.begin()+c,f.begin()+m); return true; }
static int halts=0;
static void succ(const S&w,vector<Out>&res){ res.clear(); int n=w.size(); int j=n-1; while(j>=0&&w[j])j--; vector<int> r(w.begin()+(j>=0?j+1:0),w.end()); r.insert(r.end(),T,1); vector<int> full; int used; Out o; vector<vector<int>> st;
 auto go=[&](const vector<int>&pre,int s,int p,int e){ vector<vector<int>> todo{{}}; while(!todo.empty()){ auto pk=todo.back();todo.pop_back(); out_=pre; int c=pass(s,p,e,r,pk.data(),pk.size(),used,full); if(c==1){halts++;continue;} if(c==2){ for(int a=0;a<BT+3;a++){ auto q=pk;q.push_back(a);todo.push_back(q);} continue;} finish(full,o); res.push_back(o);} };
 if(j>=1){ vector<int> pre(w.begin(),w.begin()+j-1); go(pre,0,add(w[j-1],2),0); }
 else { bool f0=!r.empty()&&r[0]==0; for(int a=0;a<BT+3;a++){ if(a>=1) go({},0,a,0); if(j<0&&a>=2&&!f0) go({},0,a,1); } if(j<0&&!f0) go({},1,2,1); }
 sort(res.begin(),res.end(),[](const Out&a,const Out&b){return a.w<b.w||(a.w==b.w&&a.dn<b.dn);}); res.erase(unique(res.begin(),res.end(),[](const Out&a,const Out&b){return a.w==b.w;}),res.end()); }
#include <unordered_set>
#include <fstream>
#include <sstream>
static unordered_set<S> patterns; static int GM=0, SEA=0;
static bool listed(const S&w){ if(!GM) return true; S t=w+S(GM-1,1); for(size_t i=0;i+GM<=t.size();i++) if(!patterns.count(t.substr(i,GM))) return false; return true; }
static bool first_listed(const S&w){ return !GM||patterns.count((w+S(GM,1)).substr(0,GM)); }
static S squeeze(const S&w){ if(!SEA) return w; S o; int b=0; for(char ch:w){ b= ch==6? b+1:0; if(b<=SEA) o+=ch; } return o; }
static bool sea_first(const S&w){ return SEA&&(int)w.size()>=SEA&&w.substr(0,SEA)==S(SEA,6); }
// succ for a word in which SEA sixes in a row stand for SEA or more (at the left end the unknown part covers the rest)
static void successors(const S&w,vector<Out>&res){ vector<S> ws{""}; size_t i=0;
 while(i<w.size()){ size_t j=i; while(j<w.size()&&w[j]==6) j++; if(j==i){ for(auto&u:ws) u+=w[i]; i++; continue; }
  int len=j-i; vector<S> n; for(auto&u:ws) for(int x=0;x<=(SEA&&len>=SEA&&i>0?3:0);x++) n.push_back(u+S(len+x,6)); ws=n; i=j; }
 res.clear(); vector<Out> r; for(auto&u:ws){ succ(u,r); for(auto&o:r) if(listed(o.w)) res.push_back({squeeze(o.w),o.dn}); }
 sort(res.begin(),res.end(),[](const Out&a,const Out&b){return a.w<b.w||(a.w==b.w&&a.dn<b.dn);}); res.erase(unique(res.begin(),res.end(),[](const Out&a,const Out&b){return a.w==b.w;}),res.end()); }
// a pass in any state through 6^n and 6^(n+1) must give outputs that differ by one 6 only
static void check_sea(){ for(int s=0;s<2;s++) for(int p=(s?2:0);p<BT;p++) for(int e=0;e<2;e++) for(int right=1;right<BT;right++) for(int next=0;next<BT;next++){
  S got[2]; int code[2]; for(int more=0;more<2;more++){ vector<int> r(SEA+more,6),full; r.push_back(right); r.push_back(next); r.insert(r.end(),T,1); int used; out_.clear(); code[more]=pass(s,p,e,r,nullptr,0,used,full); if(!code[more]) got[more]=S(full.begin(),full.end()); }
  auto cutsix=[](const S&w){ S o; int b=0; for(char ch:w){ b= ch==6? b+1:0; if(b<=SEA-3) o+=ch; } return o; };
  if(code[0]!=code[1]||(!code[0]&&(cutsix(got[0])!=cutsix(got[1])))){ printf("a stretch of 6s is not transparent: state %d %d %d then %d %d\n",s,p,e,right,next); exit(1); } } }
struct Node{ int depth; bool leaf,done; vector<pair<int,int>> child; };
static vector<Node> N; static vector<S> word; static vector<vector<Out>> suc; static bool LONG_RUNS;
static void split(int x){ bool sea=sea_first(word[x]); N[x].leaf=false; suc[x]=vector<Out>();
 for(int a=0;a<(LONG_RUNS?BT+3:BT);a++){ if(sea&&a==6) continue; S w=S(1,(char)a)+word[x]; if(!first_listed(w)) continue; int id=N.size(); int d=N[x].depth+1; N.push_back({d,true,false,{}}); word.push_back(w); suc.push_back({}); N[x].child.push_back({a,id}); } }
// the node reached by reading the runs of w from the right; an inner node if w is too short; -1 if w has a run left out
static int locate(const S&w){ if(!LONG_RUNS) for(char ch:w) if(big(ch)) return -1;
 int x=0,k=(int)w.size()-1; while(!N[x].leaf&&k>=0){ int y=-1; for(auto&c:N[x].child) if(c.first==w[k]) y=c.second; if(y<0){ puts("run without a case"); exit(1); } x=y; k--; } return x; }
int main(int argc,char**v){ if(argc<5){ puts("usage: adaptive_memory BIG LONG SECONDS NODES"); return 1; }
 BT=atoi(v[1]); LONG_RUNS=atoi(v[2]); double limit=atof(v[3]); size_t most=atol(v[4]); K=0; int DEEP=argc>5?atoi(v[5]):0; SEA=argc>6?atoi(v[6]):0;
 if(argc>7){ ifstream f(v[7]); string l; while(getline(f,l)){ istringstream q(l); int z; S w; while(q>>z) w+=(char)z; GM=w.size(); patterns.insert(w); } printf("%zu windows of %d runs\n",patterns.size(),GM); }
 if(SEA&&SEA<GM){ puts("SEA must be at least the window length"); return 1; } if(SEA) check_sea();
 N.push_back({0,true,false,{}}); word.push_back(""); suc.push_back({}); split(0);
 clock_t t0=clock(); vector<Out> res; int deepest=0;
 for(int round=0;;round++){
  size_t leaves=0; int depth=0; vector<int> from,to,wt;
  for(size_t i=0;i<N.size();i++) if(N[i].leaf){ leaves++; depth=max(depth,N[i].depth); if(!N[i].done){ successors(word[i],res); suc[i]=res; N[i].done=true; } }
  // an inner node stands for "one of my children, the opponent chooses": edges of weight 0 downwards
  for(size_t i=0;i<N.size();i++){ if(!N[i].leaf){ for(auto&c:N[i].child){ from.push_back(i); to.push_back(c.second); wt.push_back(0); } continue; }
   for(auto&o:suc[i]){ int x=locate(o.w); if(x<0) continue; from.push_back(i); to.push_back(x); wt.push_back(o.dn); } }
  size_t n=N.size(); vector<int> d(n,0),by(n,-1); vector<vector<int>> cycles; bool settled=false,deep=false;
  for(int it=1;it<=4000&&cycles.empty();it++){ bool ch=false; for(size_t e=0;e<to.size();e++){ int x=d[from[e]]+wt[e]; if(x<d[to[e]]){ d[to[e]]=x; by[to[e]]=e; ch=true; } }
   if(!ch){ settled=true; break; }
   if(DEEP){ if(*min_element(d.begin(),d.end())<=-DEEP){ deep=true; break; } continue; }
   if(it%8==0){ vector<char> seen(n,0); for(size_t a=0;a<n;a++){ if(seen[a]) continue; int x=a; vector<int> path; while(!seen[x]){ seen[x]=1; path.push_back(x); if(by[x]<0) break; x=from[by[x]]; }
     if(by[x]>=0&&seen[x]==1){ vector<int> cy; int y=x; do{ cy.push_back(y); y=from[by[y]]; }while(y!=x); cycles.push_back(cy); } for(int y:path) seen[y]=2; } } }
  int passes=0,sum=0; if(!cycles.empty()) for(int x:cycles[0]){ passes+=N[x].leaf; sum+=wt[by[x]]; }
  bool stop=(clock()-t0)/(double)CLOCKS_PER_SEC>limit||n>most;
  if(depth>deepest||settled||stop){ deepest=depth; printf("round %d: %zu cases, depth %d; %s %d passes, tail %d\n",round,leaves,depth,deep?"still a deep fall;":"losing cycle:",passes,sum); fflush(stdout); }
  if(settled){ printf("NO LOSING CYCLE: the tail falls by at most %d copies\n",-*min_element(d.begin(),d.end())); return 0; }
  if(cycles.empty()&&!deep){ puts("undecided"); return 0; }
  if(stop){ puts("stopped: not closed"); return 0; }
  vector<int> open; for(auto&cy:cycles) for(int x:cy) if(N[x].leaf) open.push_back(x);
  if(deep){ vector<char> seen(n,0); for(size_t a=0;a<n;a++) if(d[a]<=-DEEP){ int x=a; while(!seen[x]){ seen[x]=1; if(by[x]<0) break; x=from[by[x]]; } } for(size_t a=0;a<n;a++) if(seen[a]&&N[a].leaf) open.push_back(a); }
  sort(open.begin(),open.end()); open.erase(unique(open.begin(),open.end()),open.end()); for(int x:open) split(x); } }
