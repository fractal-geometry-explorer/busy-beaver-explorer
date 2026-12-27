// What must be remembered: is a list of runs safe if each place looks like a place of a real run?  A place is seen as
// (state of a 39-state automaton that reads the remainders mod 4 of the runs before it, the next K runs), a run being
// exact below 16 and a remainder mod 4 from 16 on.  First collects the places seen in runs from random tapes with long
// runs (long runs redrawn at random every trip), then builds random lists all of whose places were seen, and runs them.
//   g++ -O2 -o places places.cpp ; ./places K SEED TAPES TRIPS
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

static mt19937 g;static int U(int a,int b){return a+(int)(g()%(b-a+1));}
// runs a list; long runs redrawn at every trip start; returns trip of halt or -1
static int go(vector<long> r,int trips,int LO,double p){
  for(int k=0;k<trips;k++){for(auto&x:r)if(x>=LO)x=LO+(x-LO)%4+((g()%1000)<p*1000?0:4*U(1,12));
    build(r);bool ok=true;long mv=0;do{ok=step();mv++;}while(ok&&!(st==A&&L.empty()&&h==0)&&mv<200000);
    if(!ok)return k;if(mv>=200000)return -2;list(r);if(r.size()>40)return -3;}
  return -1;}

static const int DL[39][4]={{1,2,3,4},{5,6,7,8},{9,10,11,12},{10,11,12,9},{11,12,9,10},{13,14,15,16},{17,6,18,19},{15,16,13,14},{2,3,4,1},{4,1,2,3},{20,21,22,23},{16,13,14,15},{3,4,1,2},{24,6,25,26},{8,5,6,7},{12,9,10,11},{6,7,8,27},{6,25,26,24},{26,24,6,25},{7,8,5,6},{27,6,7,8},{28,10,11,12},{10,11,12,9},{11,12,9,29},{6,18,19,17},{19,17,6,18},{14,15,16,13},{13,14,30,31},{23,20,21,22},{32,33,34,35},{12,9,10,11},{6,7,8,24},{27,6,7,8},{28,10,11,12},{10,11,12,9},{11,12,9,36},{37,38,34,35},{27,6,7,8},{28,10,11,12}};
static int LO=16,MODE;
// key of place j: (phi before j, symbols j..j+K-1)   0 = end
static int cl(long x){return x<LO?x:LO+x%4;}
static vector<string> keys(const vector<long>&r,int K){vector<string> o;int q=0;
  for(size_t j=0;j<r.size();j++){string k(1,(char)('A'+q));for(int i=0;i<K;i++)k+=(char)('A'+(j+i<r.size()?cl(r[j+i]):0));o.push_back(k);q=DL[q][r[j]%4];}return o;}
int main(int c,char**v){int K=atoi(v[1]);g.seed(atoi(v[2]));long T=atol(v[3]);long trips=atol(v[4]);
  map<string,int> set;long tot=0;
  for(long t=0;t<T;t++){vector<long> r;int n=U(3,9);for(int i=0;i<n;i++)r.push_back(U(LO,LO+3));
    for(int k=0;k<trips;k++){for(auto&x:r)if(x>=LO)x=LO+(x-LO)%4+((g()%2)?0:4*U(1,8));
      build(r);bool ok=true;long mv=0;do{ok=step();mv++;}while(ok&&!(st==A&&L.empty()&&h==0)&&mv<200000);
      if(!ok){puts("halt in sampling");break;}list(r);if(r.size()>40)break;for(auto&k:keys(r,K))set[k]++;tot++;
      if(tot==T*trips/8||tot==T*trips/4||tot==T*trips/2||tot==T*trips)printf("trips %ld keys %zu\n",tot,set.size());}}
  // random lists of the language: next key must overlap
  map<string,vector<string>> nx;for(auto&p:set)nx[p.first.substr(0,K)].push_back(p.first); // phi + first K-1 symbols
  long N=0,H=0;map<string,int> why;
  for(int t=0;t<40000;t++){string cur; // start keys: phi=3
    vector<string> st0;static vector<string> S0;if(S0.empty())for(auto&p:set)if(p.first[0]=='A'+0)S0.push_back(p.first);
    cur=S0[g()%S0.size()];vector<long> r;bool good=false;
    for(int j=0;j<14;j++){int x=cur[1]-'A';r.push_back(x);if(K==1){ if(g()%6==0){good=true;break;} }
      else if(cur[2]=='A'){good=true;break;}
      int q=DL[cur[0]-'A'][x%4];string pre(1,(char)('A'+q));pre+=cur.substr(2);auto it=nx.find(pre);if(it==nx.end())break;cur=it->second[g()%it->second.size()];}
    if(!good)continue;N++;int h=go(r,40,LO,.5);if(h>=0){H++;string z;for(long x:r)z+=to_string(x)+" ";if(r.size()<=5)why[z]=h;}}
  printf("K %d: lists of the language %ld, halting %ld\n",K,N,H);for(auto&p:why)printf(" %s(%d);",p.first.c_str(),p.second);
}
