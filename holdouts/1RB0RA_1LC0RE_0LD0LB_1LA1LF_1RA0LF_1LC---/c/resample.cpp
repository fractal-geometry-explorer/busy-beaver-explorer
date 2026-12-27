// Trip by trip on plain run lengths, forgetting the long ones: at every trip start each run of length >= LO gets a new
// random length of the same remainder mod 4 (with probability P); with FINE also in the middle of trips, about every
// FINE moves (1: at every move).  Counts the tapes that halt.
//   g++ -O2 -o resample resample.cpp
//   ./resample SEED TAPES TRIPS LO P FINE [r0 r1 ...]     (without a start list: random tapes with all runs >= LO)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <string>
#include <set>
#include <map>
#include <algorithm>
using namespace std;
enum{A,B,C,D,E,F};
typedef vector<int> V;
// cells-free simulation: runs as (b,n)
struct R{int b;long n;};
static vector<R> L,Q; static int h,st; static long steps;
static void pL(int b,long n){ if(!L.empty()){R&t=L.back(); if((t.b^((t.n-1)&1))!=b){t.n+=n;return;}} else if(b==0){n--;b=1;if(!n)return;} L.push_back({b,n});}
static void pR(int b,long n){ int e=b^((n-1)&1); if(!Q.empty()){R&t=Q.back(); if(t.b!=e){t.b=b;t.n+=n;return;}} else if(e==0){n--;if(!n)return;} Q.push_back({b,n});}
static int oL(){ if(L.empty())return 0; R&t=L.back(); int e=t.b^((t.n-1)&1); if(--t.n==0)L.pop_back(); return e;}
static int oR(){ if(Q.empty())return 0; R&t=Q.back(); int b=t.b; t.b^=1; if(--t.n==0)Q.pop_back(); return b;}
static const char*M="1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---";
static bool step(){ // false: halt
  if(st==A&&!Q.empty()&&Q.back().b!=h&&Q.back().n>=4){R&r=Q.back();long k=r.n&~3L;r.n-=k;if(!r.n)Q.pop_back();pL(1-h,k);steps+=k;return true;}
  if(((st==B&&h==0)||(st==C&&h==1))&&!L.empty()){R&r=L.back();if((r.b^((r.n-1)&1))==1-h&&r.n>=2){long k=r.n&~1L;r.n-=k;if(!r.n)L.pop_back();pR(h,k);steps+=k;return true;}}
  const char*x=M+7*st+3*h; if(x[2]=='-')return false; steps++;
  int w=x[0]-'0'; st=x[2]-'A'; if(x[1]=='R'){pL(w,1);h=oR();}else{pR(w,1);h=oL();} return true;}
// list at a trip start: state A on blank cell 0 with nothing to the left
static void list(vector<long>&r){r.clear(); if(Q.empty()){r.push_back(1);return;} int i=Q.size()-1; if(Q[i].b==1){r.push_back(Q[i].n+1);i--;}else r.push_back(1); for(;i>=0;i--)r.push_back(Q[i].n);}
static void build(const vector<long>&r){L.clear();Q.clear();st=A;h=0;int b=0;vector<R> t;for(size_t i=0;i<r.size();i++){long n=r[i];int s=b;if(i==0){n--;s=1;} if(n>0)t.push_back({s,n}); b=b^((r[i]-1)&1);} for(int i=t.size();i--;)pR(t[i].b,t[i].n);}
int main(int c,char**v){ int seed=atoi(v[1]);long tapes=atol(v[2]),trips=atol(v[3]);int LO=atoi(v[4]);double p=atof(v[5]);unsigned fine=c>6?atoi(v[6]):0;
  mt19937 g(seed);auto U=[&](int a,int b){return a+(int)(g()%(b-a+1));};
  vector<long> start;for(int i=7;i<c;i++)start.push_back(atol(v[i]));long halts=0,tot=0;size_t mx=0;
  for(long t=0;t<tapes;t++){vector<long> r;if(start.empty()){int n=U(3,8);for(int i=0;i<n;i++)r.push_back(U(LO,LO+20));}else r=start;
    vector<vector<long>> hist;
    for(long k=0;k<trips;k++){
      for(auto&x:r)if(x>=LO){long q=(x-LO)%4; x=LO+q+((g()%1000)<p*1000?0:4*U(1,10));}
      hist.push_back(r);build(r);bool ok=true;long mv=0;
      do{ok=step();mv++;if(fine&&g()%fine==0){for(auto&x:L)if(x.n>=LO)x.n=LO+(x.n-LO)%4+((g()%2)?0:4*U(1,6));for(auto&x:Q)if(x.n>=LO)x.n=LO+(x.n-LO)%4+((g()%2)?0:4*U(1,6));}}while(ok&&!(st==A&&L.empty()&&h==0)&&mv<1000000);
      if(!ok){halts++;if(halts<=6){printf("HALT tape %ld trip %ld:\n",t,k);for(size_t i=hist.size()>7?hist.size()-7:0;i<hist.size();i++){for(long x:hist[i])printf(" %ld",x);puts("");}}break;}
      if(mv>=1000000){puts("long");break;}
      list(r);tot++;mx=max(mx,r.size()); if(r.size()>60)break;}
  }
  printf("LO %d p %.2f: tapes %ld trips %ld halts %ld longest list %zu\n",LO,p,tapes,tot,halts,mx);
}
