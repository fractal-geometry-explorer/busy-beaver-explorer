// Which patterns of neighbouring runs occur when far passes F and O come in random order, for 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB.
// Writes PREFIX1 .. PREFIX6, the windows of 1 to 6 runs written by the passes (tapes between two passes included), for
// adaptive_memory.cpp. A sample, not a closed set.
//   g++ -O2 -o run_patterns run_patterns.cpp && ./run_patterns 400000 1 win
// With a fourth argument each line starts with the number of times the window was written (for run_limit.cpp).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <random>
#include <algorithm>
#include <unordered_map>
using namespace std; typedef vector<int> V;
struct E{int st,p,e;}; static vector<E> A; static const int T=16;
static thread_local V rst;
static int run(V&t,int st,int p,int e,bool&tk){ size_t i=0,n=rst.size(); auto at=[&](size_t q){return q<n?rst[q]:0;};
 for(;;){ if(e&&at(i)==0) return 2; int k=at(i)-e; i++; e=0;
  for(;;){ if(!st){ while(k>=3){t.push_back(p+2);p=0;k-=3;}
     if(k==0){ if(!p){ if(t.empty()) return 2; p=t.back()+2;t.pop_back();break;} t.push_back(p); tk=i>=n; for(;i<n;i++)t.push_back(rst[i]); return 0;}
     if(k==1){t.push_back(p);p=1;break;}
     if(at(i)>=1){p+=4;e=1;break;} if(at(i+1)<1) return 1; t.push_back(p+2);p=2;i++;st=1;e=1;break; }
   else { if(k>=1){t.push_back(p);p=0;k--;st=0;continue;} if(at(i)>=1){p+=2;e=1;st=0;break;} if(at(i+1)<1) return 1; t.push_back(p);p=2;i++;e=1;break; } } } }
static void norm(V&t){ int m=t.size(); while(m>0&&t[m-1]==1)m--; t.resize(m); t.insert(t.end(),T,1); }
static unordered_map<string,long> seen[7]; static string before; static int longest=0;
// count the windows that this pass has changed
static void note(const V&t){ string w(t.begin(),t.end()); for(char ch:w) longest=max(longest,(int)ch); size_t a=0,b=0; while(a<w.size()&&a<before.size()&&w[a]==before[a]) a++;
 while(b<w.size()-a&&b+a<before.size()&&w[w.size()-1-b]==before[before.size()-1-b]) b++; long lo=a,hi=w.size()-b;
 for(int m=1;m<=6;m++) for(long i=max(0L,lo-m+1);i<hi&&i+m<=(long)w.size();i++) seen[m][w.substr(i,m)]++;
 before=w; }
// one far pass and the passes from every empty run after it; the tapes in between count too
static bool step(V&w,const E&e){ V t; bool tk; rst=w; rst.insert(rst.end(),T,1); if(run(t,e.st,e.p,e.e,tk)) return false; norm(t); note(t);
 for(int g=0;g<400;g++){ int j=t.size()-1; while(j>=0&&t[j])j--; if(j<0){ w.assign(t.begin(),t.end()-T); return true; } if(j==0){ t.erase(t.begin()); continue; }
  rst.assign(t.begin()+j+1,t.end()); int p=t[j-1]+2; t.resize(j-1); if(run(t,0,p,0,tk)) return false; norm(t); note(t); } return false; }
int main(int c,char**v){ if(c<4){ puts("usage: run_patterns PASSES SEED PREFIX"); return 1; } A={{0,4,0},{0,4,1}}; long total=atol(v[1]); mt19937 g(atoi(v[2]));
 for(long n=0;n<total;){ V w(3,6); before=""; int kind=g()%5; for(int s=0;s<400;s++){ int x= kind==0? g()&1 : kind==1? g()%8==0 : kind==2? g()%8!=0 : kind==3? (s&1)^(g()%6==0) : ((s/3)&1)^(g()%10==0);
   if(!step(w,A[x])) break;
   if(w.size()>400) w.erase(w.begin(),w.end()-400); n++; } }
 printf("longest run %d; windows of 1..6 runs:",longest); for(int m=1;m<=6;m++){ printf(" %zu",seen[m].size()); FILE*f=fopen((string(v[3])+to_string(m)).c_str(),"w"); for(auto&q:seen[m]){ if(c>4) fprintf(f,"%ld ",q.second); for(char ch:q.first) fprintf(f,"%d ",ch); fprintf(f,"\n"); } fclose(f); } puts(""); }
