//   g++ -O2 -std=c++17 -o inner_short inner_short.cpp && ./inner_short SECONDS
// Real run from blank tape, trip by trip.  Only runs with at least 4 runs behind them (to the right) count, without the
// leftmost run.  For T = 8 and 12: each time such a run gets below T cells, the distance to the nearest other one below T
// (99: there is none); the same after every trip that changes the number of runs.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <ctime>
#include <algorithm>
using namespace std;enum{A,B,C,D,E,F};
struct R{int b;long n;};static vector<R> L,Q;static int h,st;
static void pL(int b,long n){if(!L.empty()){R&t=L.back();if((t.b^((t.n-1)&1))!=b){t.n+=n;return;}}else if(b==0){n--;b=1;if(!n)return;}L.push_back({b,n});}
static void pR(int b,long n){int e=b^((n-1)&1);if(!Q.empty()){R&t=Q.back();if(t.b!=e){t.b=b;t.n+=n;return;}}else if(e==0){n--;if(!n)return;}Q.push_back({b,n});}
static int oL(){if(L.empty())return 0;R&t=L.back();int e=t.b^((t.n-1)&1);if(--t.n==0)L.pop_back();return e;}
static int oR(){if(Q.empty())return 0;R&t=Q.back();int b=t.b;t.b^=1;if(--t.n==0)Q.pop_back();return b;}
static const char*M="1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---";
static bool step(){
  if(st==A&&!Q.empty()&&Q.back().b!=h&&Q.back().n>=4){R&r=Q.back();long k=r.n&~3L;r.n-=k;if(!r.n)Q.pop_back();pL(1-h,k);return true;}
  if(((st==B&&h==0)||(st==C&&h==1))&&!L.empty()){R&r=L.back();if((r.b^((r.n-1)&1))==1-h&&r.n>=2){long k=r.n&~1L;r.n-=k;if(!r.n)L.pop_back();pR(h,k);return true;}}
  const char*x=M+7*st+3*h;if(x[2]=='-')return false;int w=x[0]-'0';st=x[2]-'A';if(x[1]=='R'){pL(w,1);h=oR();}else{pR(w,1);h=oL();}return true;}
static void list(vector<long>&r){r.clear();if(Q.empty()){r.push_back(1);return;}int i=Q.size()-1;if(Q[i].b==1){r.push_back(Q[i].n+1);i--;}else r.push_back(1);for(;i>=0;i--)r.push_back(Q[i].n);}
static void build(const vector<long>&r){L.clear();Q.clear();st=A;h=0;int b=0;vector<R> t;for(size_t i=0;i<r.size();i++){long n=r[i];int s=b;if(i==0){n--;s=1;}if(n>0)t.push_back({s,n});b=b^((r[i]-1)&1);}for(int i=t.size();i--;)pR(t[i].b,t[i].n);}

#include <map>
int main(int c,char**v){double sec=atof(v[1]);build({6});vector<long> r{6},o;map<pair<int,int>,long> mm;map<pair<int,int>,vector<long>> eg;clock_t t0=clock();long k=0;map<long,long> la;
  for(;;k++){if(k%65536==0&&(clock()-t0)/1e6>sec)break;bool ok;do ok=step();while(ok&&!(st==A&&L.empty()&&h==0));if(!ok){puts("HALT");return 1;}list(o);int n=o.size();if(o[n-1]<8)la[o[n-1]]++;
    if(n==(int)r.size()){for(int TT:{8,12})for(int j=1;j<n-4;j++)if(r[j]>=TT&&o[j]<TT){int bd=99;for(int i=1;i<n-4;i++)if(i!=j&&r[i]<TT)bd=min(bd,abs(i-j));mm[{TT,bd}]++;if(bd<5)eg.insert({{TT,bd},r});}}
    else for(int TT:{8,12}){int bd=99;for(int i=1;i<n-4;i++)for(int j=i+1;j<n-4;j++)if(o[i]<TT&&o[j]<TT)bd=min(bd,j-i);if(bd<99){mm[{TT,100+bd}]++;eg.insert({{TT,100+bd},o});}}
    r=o;}
  printf("%ld trips, %zu runs; last run below 8:",k,r.size());for(auto&e:la)printf(" %ld:%ld",e.first,e.second);puts("");for(auto&e:mm){printf("T%d %s nearest short at distance %d: %ld",e.first.first,e.first.second>=100?"after a change of the number of runs,":"becomes short,",e.first.second%100,e.second);if(eg.count(e.first)){printf("  e.g.");for(long x:eg[e.first])printf(" %ld",x);}puts("");}}
