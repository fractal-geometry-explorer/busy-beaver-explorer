//   g++ -O2 -std=c++17 -o trips trips.cpp
// All tapes that the machine can reach at the start of a trip (state A on the leftmost cell) when a run with c runs to
// its right counts as long from T(c) = P*c + Q cells (rounded up to a multiple of 4, at least 8) and of a long run only
// the remainder mod 4 is kept.  Before a trip every long run gets ADD extra cells, except at most one, which gets the
// smallest length with its remainder; all these choices are tried.  Tells whether one of the tapes halts.
//   ./trips P Q MAXRUNS MAXTAPES ORDER    (ORDER 1: breadth first, 0: depth first)
//   In the environment: ADD (a multiple of 4, default 400); WAY=FILE writes the trips that lead to the halt, one tape a
//   line (checked by py/trip_check.py).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <deque>
#include <string>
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
static int ADD=getenv("ADD")?atoi(getenv("ADD")):400;static double P_;static int Q_;static int T(int c){int t=(int)(P_*c)+Q_;t=(t+3)/4*4;return max(8,t);}
typedef unsigned long long U;
static U hv(const vector<long>&v){U h=1469598103934665603ull;for(long x:v){h^=(U)x;h*=0x9E3779B97F4A7C15ull;h^=h>>29;}h*=0xBF58476D1CE4E5B9ull;h^=h>>32;return h?h:1;}
struct HS{vector<U> t;size_t n=0,m;HS(){t.assign(1<<20,0);m=(1<<20)-1;}bool ins(U k){size_t i=k&m;while(t[i]){if(t[i]==k)return false;i=(i+1)&m;}t[i]=k;if(++n*10>m*7){vector<U> o;o.swap(t);m=m*2+1;t.assign(m+1,0);for(U x:o)if(x){size_t j=x&m;while(t[j])j=(j+1)&m;t[j]=x;}}return true;}};
int main(int c,char**v){P_=atof(v[1]);Q_=atoi(v[2]);int MR=atoi(v[3]);size_t MX=atol(v[4]);int ord=atoi(v[5]);HS S;deque<string> q;const char*PF=getenv("WAY");vector<unsigned> par;vector<string> all;deque<unsigned> qi;unsigned me=~0u;long halts=0,cut=0,skip=0;int longest=0;
  auto canon=[&](vector<long>&r){int k=r.size();for(int i=0;i<k;i++){int t=T(k-1-i);if(r[i]>=t)r[i]=t+(r[i]-t)%4;}};
  auto put=[&](vector<long> r){canon(r);if((int)r.size()>MR){cut++;return;}if(S.ins(hv(r))){longest=max(longest,(int)r.size());string s;for(long x:r)s.push_back((char)x);q.push_back(s);if(PF){qi.push_back(all.size());all.push_back(s);par.push_back(me);}}};
  put({6});vector<long> r,o;
  while(!q.empty()&&S.n<MX&&!halts){string s;if(ord){s=q.front();q.pop_front();}else{s=q.back();q.pop_back();}
    if(PF){if(ord){me=qi.front();qi.pop_front();}else{me=qi.back();qi.pop_back();}}int k=s.size();vector<int> lg;r.resize(k);for(int i=0;i<k;i++){r[i]=(unsigned char)s[i];if(r[i]>=T(k-1-i))lg.push_back(i);}
    for(int w=-1;w<(int)lg.size();w++){vector<long> x=r;for(int j=0;j<(int)lg.size();j++)if(j!=w)x[lg[j]]+=ADD;
      build(x);long mv=0;bool ok;do{ok=step();mv++;}while(ok&&!(st==A&&L.empty()&&h==0)&&mv<100000);if(!ok){halts++;printf("  halting list:");for(long y:x)printf(" %ld",y);puts("");if(PF){FILE*f=fopen(PF,"w");vector<unsigned> w;for(unsigned i=me;i!=~0u;i=par[i])w.push_back(i);for(size_t i=w.size();i--;){for(char z:all[w[i]])fprintf(f,"%d ",(int)(unsigned char)z);fputs("\n",f);}fclose(f);printf("  way of %zu trips\n",w.size());}break;}if(mv>=100000){skip++;continue;}list(o);put(o);}}
  printf("T(c)=%.1fc+%d runs<=%d: %s, %zu lists, halts %ld, cut %ld, skip %ld, longest %d\n",P_,Q_,MR,q.empty()?"ALL SEEN":(halts?"HALT":"stopped"),S.n,halts,cut,skip,longest);}
