//   g++ -O3 -std=c++17 -o long_starts long_starts.cpp && ./long_starts X SECONDS SEED TRIPS
// Tests the neighbour rule on tapes that the real run does not visit: 1000 trip starts of the first 3 million trips, with every run
// of 8 or more cells replaced by a random length from X to 2X with the same remainder mod 4, each followed for TRIPS trips.
// A run of 8 to 11 cells gets short in a trip if the trip ends differently when this run is 400 cells longer.  Prints every
// such run (in brackets, "cN": N runs behind it) whose left neighbour has less than 8 cells or whose right neighbour has 2.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <random>
#include <cstdint>
#include <unordered_map>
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
// ./pert X SECONDS SEED MAXTRIPS : tapes with the remainders of real ones, long runs X..2X
static long mv;static bool trip(){do{if(!step())return false;mv++;}while(!(st==A&&L.empty()&&h==0));return true;}
int main(int c,char**v){long X=atol(v[1]);double sec=atof(v[2]);mt19937_64 g(atoi(v[3]));long MT=atol(v[4]);
 vector<vector<long>> S;build({6});vector<long> r{6},o;for(long k=0;k<3000000;k++){trip();if(g()%3000==0){list(o);S.push_back(o);}}
 clock_t t0=clock();long T=0,tr=0,ha=0,b1=0,b2=0,tests=0,ev=0,n3=0;string ex,hx;
 while((clock()-t0)/1e6<sec){r=S[g()%S.size()];int m0=r.size();for(int i=0;i<m0;i++)if(r[i]>=8){long y=X+g()%(X+1);r[i]=y-(y&3)+(r[i]&3);if(r[i]<8)r[i]+=4;}vector<long> r0=r;T++;bool bad=false;int f1=0,f2=0;
  build(r);for(long k=0;k<MT;k++){if(!trip()){ha++;if(hx.empty()||1){hx="";for(long y:r0)hx+=" "+to_string(y);hx+=" after "+to_string(k)+" broken before "+to_string(f1)+to_string(f2);}break;}
   tr++;list(o);int m=r.size();vector<int> js;for(int j=1;j<m;j++)if(r[j]>=8&&r[j]<12)js.push_back(j);
   if(!js.empty()){auto sL=L,sQ=Q;for(int j:js){auto x=r;x[j]+=400;build(x);bool ok=trip();vector<long> p;bool df=!ok;if(ok){list(p);df=p.size()!=o.size();if(!df)for(size_t i=0;i<p.size();i++){long a=p[i]<8?p[i]:8+(p[i]&3),b=o[i]<8?o[i]:8+(o[i]&3);if(a!=b)df=true;}}
      if(df){ev++;if(r[j-1]<8){f1++;}if(j+1<m&&r[j+1]==2){f2++;}if(r[j-1]<8||(j+1<m&&r[j+1]==2)){bad=true;printf("EX %ld c%d",k,m-1-j);for(int q=max(0,j-4);q<min(m,j+5);q++)printf(q==j?" [%ld]":" %ld",r[q]);printf(" ->");for(int q=max(0,j-4);q<(int)o.size()&&q<j+6;q++)printf(" %ld",o[q]);puts("");}if((r[j-1]<8||(j+1<m&&r[j+1]==2))&&ex.empty()){ex=to_string(k)+":";for(long y:r)ex+=" "+to_string(y);ex+=" place "+to_string(j);ex+=" start";for(long y:r0)ex+=" "+to_string(y);}}}L=sL;Q=sQ;st=A;h=0;}
   if(o.size()>1&&o.back()<=3)n3++;r=o;}
  b1+=f1>0;b2+=f2>0;}
 printf("X=%ld: %ld tapes, %ld trips, %ld gets short, left broken in %ld tapes, right broken in %ld, last<=3 in %ld trips, HALT %ld\n  first broken: %s\n  halt: %s\n",X,T,tr,ev,b1,b2,n3,ha,ex.c_str(),hx.c_str());}
