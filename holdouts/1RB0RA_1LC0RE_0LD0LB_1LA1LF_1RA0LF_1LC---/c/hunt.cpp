//   g++ -O2 -std=c++17 -o hunt hunt.cpp
// Like trips.cpp (same choices before each trip, same T(c) = P*c + Q), but it looks for a halt in long tapes: it goes on
// evenly from tapes of all kinds of ends, sorted by the length of the last run, and prefers a short last run.
//   ./hunt P Q MAXRUNS SECONDS SEED
//   In the environment: ADD and WAY as in trips.cpp; KS and CO: a long run with at least CO runs behind it may be set to
//   its shortest length only if fewer than KS other runs with at least CO behind are short, and none of them is
//   nearer than DI places.
//   FULL=1 tries more lengths: one long run at 0, 4, 8 or 12 cells above its shortest, or two at their shortest;
//   FULL=2 also three at their shortest, and more offsets.  FULL=0 (default) and trips.cpp only try one run at its
//   shortest.  A halt is a real halt of the game with redrawn lengths; "no halt" holds only for the lengths tried.
// "ALL SEEN" means that the search is complete for tapes of at most MAXRUNS runs.
//   CTX=W (2 or 3): instead of KS, CO and DI, a long run may be set to its shortest length only if the W runs on each side
//   look as in one line of the file ctxW (data/ctx2, data/ctx3; written by short_contexts.cpp).  DUMP=FILE lists the tapes.
//   NEXT=1: instead of all these, a long run may be set to its shortest length only if its left neighbour is long (8 or more)
//   and its right neighbour is not a run of 2 cells (NEXT=2: only the left half of this rule, NEXT=3: only the right half).
//   LEFT=N asks for a left neighbour of at least N cells instead of 8.  LOW=1 also stops at a last run of 3 cells or less.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <deque>
#include <string>
#include <algorithm>
#include <set>
#include <fstream>
#include <cmath>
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
static int ADD=getenv("ADD")?atoi(getenv("ADD")):400;static double P_;static int Q_;static int CW=0;static set<string> CX;static int FU=getenv("FULL")?atoi(getenv("FULL")):0;static int NX=getenv("NEXT")?atoi(getenv("NEXT")):0;static bool LOW=getenv("LOW");static int LEFT=getenv("LEFT")?atoi(getenv("LEFT")):8;static int DI=getenv("DI")?atoi(getenv("DI")):0;static int CO=getenv("CO")?atoi(getenv("CO")):0;static int KS=getenv("KS")?atoi(getenv("KS")):99;static int T(int c){int t=(int)(P_*c)+Q_;t=(t+3)/4*4;return max(8,t);}
typedef unsigned long long U;
static U hv(const vector<long>&v){U h=1469598103934665603ull;for(long x:v){h^=(U)x;h*=0x9E3779B97F4A7C15ull;h^=h>>29;}h*=0xBF58476D1CE4E5B9ull;h^=h>>32;return h?h:1;}
struct HS{vector<U> t;size_t n=0,m;HS(){t.assign(1<<20,0);m=(1<<20)-1;}bool ins(U k){size_t i=k&m;while(t[i]){if(t[i]==k)return false;i=(i+1)&m;}t[i]=k;if(++n*10>m*7){vector<U> o;o.swap(t);m=m*2+1;t.assign(m+1,0);for(U x:o)if(x){size_t j=x&m;while(t[j])j=(j+1)&m;t[j]=x;}}return true;}};

#include <map>
#include <random>
#include <ctime>
int main(int c,char**v){P_=atof(v[1]);if(getenv("CTX")){CW=atoi(getenv("CTX"));ifstream f("ctx"+to_string(CW));string l,a;while(getline(f,l))CX.insert(l.substr(0,l.find(' ')));}Q_=atoi(v[2]);int MR=atoi(v[3]);double sec=atof(v[4]);mt19937 g(atoi(v[5]));const char*PF=getenv("WAY");vector<string> all;vector<unsigned> par;unsigned me=~0u;HS S;map<pair<int,int>,vector<string>> B;clock_t t0=clock();long pops=0;map<int,long> low;int longest=0;
  auto canon=[&](vector<long>&r){int k=r.size();for(int i=0;i<k;i++){int t=T(k-1-i);if(r[i]>=t)r[i]=t+(r[i]-t)%4;}};
  auto tag=[&](size_t i){string z;if(PF)for(int j=0;j<4;j++)z.push_back((char)(i>>8*j));return z;};
  FILE*DF=getenv("DUMP")?fopen(getenv("DUMP"),"w"):nullptr;int DN=getenv("DN")?atoi(getenv("DN")):99;auto put=[&](vector<long> r){canon(r);int n=r.size();if(n>MR)return;if(S.ins(hv(r))){longest=max(longest,n);if(DF&&n<=DN){for(long x:r)fputc(x<8?(int)('0'+x):(int)("abcd"[x%4]),DF);fputc(10,DF);}string s;int sh=0;for(int i=0;i<n;i++){s.push_back((char)r[i]);if(i&&r[i]<T(n-1-i))sh++;}low[r.back()]++;B[{(int)min(r.back(),12L)*32+n,min(sh,7)}].push_back(s+tag(all.size()));if(PF){all.push_back(s);par.push_back(me);}}};
  put({6});vector<long> r,o;vector<pair<int,int>> keys;long it=0;
  while((clock()-t0)/1e6<sec&&S.n<100000000){if(it++%4096==0||keys.size()<40){keys.clear();for(auto&b:B)if(!b.second.empty())keys.push_back(b.first);if(keys.empty()){puts("ALL SEEN");break;}}
    size_t w=keys.size();size_t z;if(g()%2)z=(size_t)(w*pow((g()%100000)/1e5,2.5));else z=g()%w;auto&b=B[keys[z]];if(b.empty())continue;size_t i=g()%3?b.size()-1-g()%min<size_t>(b.size(),50):g()%b.size();string s=b[i];b[i]=b.back();b.pop_back();pops++;
    if(PF){me=0;for(int j=0;j<4;j++)me|=(unsigned)(unsigned char)s[s.size()-4+j]<<8*j;s.resize(s.size()-4);}int k=s.size();vector<int> lg;r.resize(k);for(int i=0;i<k;i++){r[i]=(unsigned char)s[i];if(r[i]>=T(k-1-i))lg.push_back(i);}
    int in=0;for(int i=1;i<k;i++)if(k-1-i>=CO&&r[i]<T(k-1-i))in++;vector<vector<long>> ch;auto okw=[&](int w){int p=lg[w];if(NX)return p>0&&(NX==3||r[p-1]>=LEFT)&&(NX==2||p+1==k||r[p+1]!=2);if(p==0)return !CW;if(CW){string z;for(int i=p-CW;i<=p+CW;i++)z+=i<0?'<':i>=k?'|':r[i]<8?(char)('0'+r[i]):"abcd"[r[i]&3];if(k-1-p<4)z+=to_string(k-1-p);return CX.count(z)>0;}if(k-1-lg[w]<CO)return true;if(in>=KS)return false;for(int i=1;i<k;i++)if(k-1-i>=CO&&r[i]<T(k-1-i)&&abs(i-lg[w])<DI)return false;return true;};
    {vector<long> all0=r;for(int i:lg)all0[i]+=ADD;ch.push_back(all0);for(int w=0;w<(int)lg.size();w++)if(okw(w)){for(int j=0;j<max(1,FU*4);j++){auto x=all0;x[lg[w]]=r[lg[w]]+4*j;ch.push_back(x);}if(FU)for(int u=0;u<w;u++)if(okw(u)&&(lg[w]-lg[u]>=DI||k-1-lg[w]<CO)){auto x=all0;x[lg[w]]=r[lg[w]];x[lg[u]]=r[lg[u]];ch.push_back(x);if(FU>1){for(int j=1;j<4;j++){auto y=x;y[lg[w]]+=4*j;ch.push_back(y);y=x;y[lg[u]]+=4*j;ch.push_back(y);}for(int z=0;z<u;z++)if(okw(z)&&(lg[u]-lg[z]>=DI||k-1-lg[u]<CO)){auto y=x;y[lg[z]]=r[lg[z]];ch.push_back(y);}}}}}
    for(auto&x:ch){build(x);long mv=0;bool ok;do{ok=step();mv++;}while(ok&&!(st==A&&L.empty()&&h==0)&&mv<100000);if(ok&&LOW){list(o);ok=o.size()<2||o.back()>3;}if(!ok){printf("DI=%d KS=%d CO=%d ",DI,KS,CO);printf("HALT T=%.1fc+%d after %zu lists, %.0f s, longest %d:",P_,Q_,S.n,(clock()-t0)/1e6,longest);for(long y:x)printf(" %ld",y);puts("");if(PF){FILE*f=fopen(PF,"w");vector<unsigned> w;for(unsigned i=me;i!=~0u;i=par[i])w.push_back(i);for(size_t i=w.size();i--;){for(char z:all[w[i]])fprintf(f,"%d ",(int)(unsigned char)z);fputs("\n",f);}fclose(f);printf("  way of %zu trips\n",w.size());}return 0;}if(mv>=100000)continue;list(o);put(o);}}
  printf("DI=%d KS=%d CO=%d ",DI,KS,CO);printf("T=%.1fc+%d MR %d: no halt, %zu lists, %ld popped, longest %d; lists by last run:",P_,Q_,MR,S.n,pops,longest);for(auto&e:low)if(e.first<8)printf(" %d:%ld",e.first,e.second);puts("");}
