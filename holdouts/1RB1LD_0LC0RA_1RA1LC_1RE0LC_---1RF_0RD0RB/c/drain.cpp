// Beam search for sequences of far passes that drain the tail, with the whole tape remembered (README, "How far can
// the tail fall"). Far passes enter as F = B4 or O = B4' (mode 2) or in any head state (mode 1).
//   drain PASSES WIDTH MODE MEM      (the README uses 90 200000 2 400 and 130 1500000 2 400; the last needs about 15 minutes)
//   drain PASSES WIDTH MODE MEM LIMIT drops every tape with a run of LIMIT or more ones and counts the fall
//   from the highest tail so far, with at most WIDTH/20 tapes for each fall (check of
//   adaptive_memory.cpp). A seventh argument drops the 6s at the left end after each far pass. F and O cross them unchanged, so in
//   mode 2 nothing is lost; in mode 1 it gives the passes more freedom than a real tape, the freedom of adaptive_memory.cpp
// hostile far passes on a tape that forgets nothing: beam search for the lowest tail after m far passes
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <random>
#include <algorithm>
#include <unordered_set>
#include <thread>
using namespace std; typedef vector<int> V;
struct E{int st,p,e;}; static vector<E> A; static const int T=16; static int GB=0; static string GH; static int GN=0;
struct N{ string w; int n; int mn; string h; };  // region (runs), tail change, history of entries
static thread_local V rst;
static int run(V&t,int st,int p,int e,bool&tk){ size_t i=0,n=rst.size(); auto at=[&](size_t q){return q<n?rst[q]:0;};
 for(;;){ if(e&&at(i)==0) return 2; int k=at(i)-e; i++; e=0;
  for(;;){ if(!st){ while(k>=3){t.push_back(p+2);p=0;k-=3;}
     if(k==0){ if(!p){ if(t.empty()) return 2; p=t.back()+2;t.pop_back();break;} t.push_back(p); tk=i>=n; for(;i<n;i++)t.push_back(rst[i]); return 0;}
     if(k==1){t.push_back(p);p=1;break;}
     if(at(i)>=1){p+=4;e=1;break;} if(at(i+1)<1) return 1; t.push_back(p+2);p=2;i++;st=1;e=1;break; }
   else { if(k>=1){t.push_back(p);p=0;k--;st=0;continue;} if(at(i)>=1){p+=2;e=1;st=0;break;} if(at(i+1)<1) return 1; t.push_back(p);p=2;i++;e=1;break; } } } }
static int LIMIT=1000; static bool STRIP=false; static bool shorter(const V&t){ for(int x:t) if(x>=LIMIT) return false; return true; }
static bool norm(V&t,int&n){ int m=t.size(); while(m>0&&t[m-1]==1)m--; n+=(int)t.size()-m-T; t.resize(m); t.insert(t.end(),T,1); return true; }
static bool step(const N&a,int x,N&b){ V t(a.w.begin(),a.w.end()); t.insert(t.end(),T,1); b.n=a.n;b.mn=a.mn; bool tk; rst=t;t.clear(); E e=A[x]; if(run(t,e.st,e.p,e.e,tk)) return false; norm(t,b.n); if(!shorter(t)) return false; b.mn=min(b.mn,b.n); if(LIMIT<1000) b.n=min(b.n,0);
  for(int g=0;g<400;g++){ int j=t.size()-1; while(j>=0&&t[j])j--; if(j<0){ for(size_t q=0;q+T<t.size();q++) if(t[q]>120) return false; size_t z=0; if(STRIP) while(z+T+3<t.size()&&t[z]==6) z++; b.w.assign(t.begin()+z,t.end()-T); b.h=a.h+char('0'+x); return true; } if(j==0){ t.erase(t.begin()); continue; } rst.assign(t.begin()+j+1,t.end()); int p=t[j-1]+2; t.resize(j-1); if(run(t,0,p,0,tk)) return false; norm(t,b.n); if(!shorter(t)) return false; b.mn=min(b.mn,b.n); if(LIMIT<1000) b.n=min(b.n,0); if(b.n>a.n+12) return false; } return false; }
int main(int c,char**v){ int M=atoi(v[1]); if(c>5) LIMIT=atoi(v[5]); STRIP=c>6; size_t B=atol(v[2]); int mode=atoi(v[3]); if(mode==2) A={{0,4,0},{0,4,1}}; else { for(int p=1;p<=22;p++)A.push_back({0,p,0}); for(int p=2;p<=22;p++)A.push_back({0,p,1}); A.push_back({1,2,1}); }
 vector<N> cur{{string(3,6),0,0,""}}; mt19937 g(1); size_t MEM= c>4?atoi(v[4]):40;
 for(int m=1;m<=M;m++){ vector<vector<N>> part(4); vector<thread> th; for(int w=0;w<4;w++) th.emplace_back([&,w]{ N b; for(size_t i=w;i<cur.size();i+=4) for(size_t x=0;x<A.size();x++) if(step(cur[i],x,b)) part[w].push_back(b); }); for(auto&t:th)t.join();
   vector<N> nx; for(auto&p:part) for(auto&z:p) nx.push_back(move(z)); shuffle(nx.begin(),nx.end(),g); stable_sort(nx.begin(),nx.end(),[](const N&a,const N&b){return a.n<b.n;});
   unordered_set<string> seen; cur.clear(); vector<size_t> level(200,0); for(auto&z:nx){ string k=z.w.size()>MEM? z.w.substr(z.w.size()-MEM):z.w; size_t&kept=level[min(199,max(0,-z.n))]; if(LIMIT<1000&&kept>=B/20) continue; if(seen.insert(k).second){ kept++; cur.push_back(move(z)); if(cur.size()>=B) break; } }
   if(cur.empty()) return 0; if(cur[0].n<GN){GN=cur[0].n;GH=cur[0].h;} if(m%10==0){ int mn=0; for(auto&z:cur) mn=min(mn,z.mn); GB=min(GB,mn); printf("far %d lowest now %d ever %d worst kept %d region %zu\n",m,cur[0].n,mn,cur.back().n,cur[0].w.size()); fflush(stdout);} }
 printf("history:"); printf(" best %d after %zu passes:",GN,GH.size()); for(char ch:GH){ E e=A[ch-'0']; printf(" %s%d%s",e.st?"F":"B",e.p,e.e?"'":""); } puts(""); }
