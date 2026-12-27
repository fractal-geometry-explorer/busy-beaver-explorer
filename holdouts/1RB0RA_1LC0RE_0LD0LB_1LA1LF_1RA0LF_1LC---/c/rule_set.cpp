// Looks for a closed set of tapes for 1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC--- under the rule on short runs: a run of 8
// or more cells may only become short in a trip if the CTX runs on each side look as in a line of the file ctxCTX.
// The rule is asked when the head first reaches the run in a trip; there the length is chosen: 8-11, or "very long".
// Letters of the tape: lengths 1-15 exactly, 16-19 for 16 or more by remainder; a very long run may be used up in a trip.
//
// Right of the head the tape is an exact stack (a pushdown system, so its reachable set is computed exactly).  Left of
// the head only a summary is kept: the last K0 runs and the class of the word below them.  Two words are in one class if
// a list of tests answers alike.  A set that is closed and has no bad tape proves the statement whatever the classes
// are; a bad tape leads to a new test, and the search starts again.  Bad: the machine halts, or a trip starts with a last
// run of 3 cells or less.
// The tests jump over whole cycles of the counter (jumpc; `./rule_set test` compares that with the plain simulation).
//
//   g++ -O3 -std=c++17 -o rule_set rule_set.cpp
//   CTX=3 PB=1 RO=1 FM=1 HN=60 MAXE=70000000 ./rule_set 2 8 8 SECONDS [TESTFILE]      (several copies may share TESTFILE)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <string>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <random>
#include <sstream>
#include <cmath>
#include <unistd.h>
#include <sys/mman.h>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef unsigned char uc;
static const char*M="1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---";
enum{A,B,C,D,E,F};
static int K0,LO,CAP; static const int BOT=63,HU=16;static int DI=4,CO=4,NO=1;static inline int dec(int n){return n==HU?HU+3:n-1;}                  // BOT: blank tape
// a run: start bit * 32 + length class
static inline int S(int b,int n){return b*32+n;} static inline int sb(int s){return (s>>5)&1;} static inline int sn(int s){return s&31;}
static inline int cls(int n){return n<=CAP?n:CAP-3+((n-(CAP-3))&3);}
static inline int endb(int b,long n){return b^((n-1)&1);}
static inline int norm(int s){return s&63;}
// right letters: bit 6 = the run below it was not touched in this trip; bits 7-12 = class of what lies to its right, as far as the rule needs it
#include <set>
#include <map>
#include <array>
#include <fstream>
static int CW=2;static set<string> CX;static int RN,LN;static vector<array<int,12>> RT,LT;static vector<vector<array<char,4>>> OKT; // OKT[left][right][remainder]
static inline int ltr(int n){return n<LO?n:8+(n&3);} static const char LC[]="?1234567abcd";
static void rules(){ // classes of the right side (letters read from the end of the tape) and of the left side (runs touched so far)
  auto mini=[](vector<array<int,12>>&T,vector<string>&out){int n=T.size();vector<int> c(n);map<string,int> m;for(int i=0;i<n;i++)c[i]=m.emplace(out[i],m.size()).first->second;
    for(size_t k=0;k!=m.size();){k=m.size();m.clear();vector<int> d(n);for(int i=0;i<n;i++){string z=to_string(c[i]);for(int a=1;a<12;a++)z+=","+to_string(c[T[i][a]]);d[i]=m.emplace(z,m.size()).first->second;}c=d;}
    vector<array<int,12>> U(m.size());vector<string> o(m.size());for(int i=0;i<n;i++){o[c[i]]=out[i];for(int a=1;a<12;a++)U[c[i]][a]=c[T[i][a]];}int st=c[0];T=U;out=o;return st;};
  map<pair<string,int>,int> id;vector<pair<string,int>> q;auto get=[&](string w,int c){auto k=make_pair(w,c);auto it=id.find(k);if(it!=id.end())return it->second;int i=q.size();id[k]=i;q.push_back(k);return i;};
  get(string(CW,'|'),0);for(size_t i=0;i<q.size();i++){RT.push_back({});for(int a=1;a<12;a++){auto z=q[i];int t=get((string(1,LC[a])+z.first).substr(0,CW),min(4,z.second+1));RT[i][a]=t;}}
  set<string> LP,RP;for(auto&x:CX){LP.insert(x.substr(0,CW+1));RP.insert(x.substr(CW+1));}
  vector<string> ro,lo;for(auto&z:q){string r=z.first+(z.second<4?to_string(z.second):"");string o;for(auto&l:LP)o+=CX.count(l+r)?'1':'0';ro.push_back(o);}
  int r0=mini(RT,ro);RN=RT.size();if(r0)swap(RT[0],RT[r0]),swap(ro[0],ro[r0]);if(r0)for(auto&t:RT)for(int a=1;a<12;a++)t[a]=t[a]==0?r0:t[a]==r0?0:t[a];
  vector<string> lq;map<string,int> li;auto gl=[&](string w){auto it=li.find(w);if(it!=li.end())return it->second;int i=lq.size();li[w]=i;lq.push_back(w);return i;};
  gl(string(CW,'<'));for(size_t i=0;i<lq.size();i++){LT.push_back({});for(int a=1;a<12;a++){int t=gl((lq[i]+LC[a]).substr(1));LT[i][a]=t;}}
  for(auto&l:lq){string o;for(int m=0;m<4;m++)for(auto&r:RP)o+=(l!=string(CW,'<')&&CX.count(l+"abcd"[m]+r))?'1':'0';lo.push_back(o);}
  int l0=mini(LT,lo);LN=LT.size();if(l0){swap(LT[0],LT[l0]);swap(lo[0],lo[l0]);for(auto&t:LT)for(int a=1;a<12;a++)t[a]=t[a]==0?l0:t[a]==l0?0:t[a];}
  OKT.assign(LN,vector<array<char,4>>(RN));vector<string> LPv(LP.begin(),LP.end()),RPv(RP.begin(),RP.end());
  // allowed iff some context has this left class and this right class
  for(int l=0;l<LN;l++)for(int r=0;r<RN;r++)for(int m=0;m<4;m++){bool ok=false;for(size_t i=0;i<LPv.size()&&!ok;i++)if(ro[r][i]=='1'&&LPv[i][CW]=="abcd"[m]){auto t=li.find(LPv[i].substr(0,CW));if(t==li.end())continue;string o;for(int mm=0;mm<4;mm++)for(auto&rr:RPv)o+=CX.count(LPv[i].substr(0,CW)+"abcd"[mm]+rr)?'1':'0';ok=o==lo[l];}OKT[l][r][m]=ok;}
  printf("rule: %zu contexts, %d left classes, %d right classes\n",CX.size(),LN,RN);if(RN>63||LN>40){puts("too many classes");exit(1);}}
static inline int rcl(int g){return g==BOT?0:g>>7;}
static inline int above(int g,bool fr){int c=g==BOT?0:RT[rcl(g)][ltr(sn(g))];return ((fr||g==BOT)?64:0)|c<<7;}
// control = state + 6*frontier + 12*reg; reg: 0 no inner short run among the last 3 touched, 1..3 its distance, 4 nothing touched yet

struct Tab{vector<u64> t;size_t n,m;void clear(){t.assign(1<<16,~0ull);n=0;m=(1<<16)-1;}
  static u64 h(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;return x^(x>>32);}
  bool ins(u64 k){size_t i=h(k)&m;while(t[i]!=~0ull){if(t[i]==k)return false;i=(i+1)&m;}t[i]=k;if(++n*10>m*7)grow();return true;}
  void grow(){vector<u64> o;o.swap(t);m=m*2+1;t.assign(m+1,~0ull);for(u64 k:o)if(k!=~0ull){size_t i=h(k)&m;while(t[i]!=~0ull)i=(i+1)&m;t[i]=k;}}};

// ---- plain simulation on run lengths, for the tests ----
struct R{int b;long n;}; static thread_local vector<R> gL,gQ; static thread_local int gh,gs; static const long BIG=1200;
static inline long lg(int n){return n>=HU?BIG+(n&3):n;}
static inline void gro(long&n){}      // a run that becomes long is taken as very long at once
static void mL(int b,long n){if(!gL.empty()){R&t=gL.back();if(endb(t.b,t.n)!=b){t.n+=n;gro(t.n);return;}}else if(b==0){n--;b=1;if(!n)return;}gL.push_back({b,n});}
static void mR(int b,long n){int e=endb(b,n);if(!gQ.empty()){R&t=gQ.back();if(t.b!=e){t.b=b;t.n+=n;gro(t.n);return;}}else if(e==0){if(--n==0)return;}gQ.push_back({b,n});}
static bool gstep(){
  if(gs==A&&!gQ.empty()&&gQ.back().b!=gh&&gQ.back().n>=4){R&r=gQ.back();long k=r.n&~3L;r.n-=k;if(!r.n)gQ.pop_back();mL(1-gh,k);return true;}
  if(((gs==B&&gh==0)||(gs==C&&gh==1))&&!gL.empty()){R&r=gL.back();if(endb(r.b,r.n)==1-gh&&r.n>=2){long k=r.n&~1L;r.n-=k;if(!r.n)gL.pop_back();mR(gh,k);return true;}}
  const char*x=M+7*gs+3*gh;if(x[2]=='-')return false;int w=x[0]-'0';gs=x[2]-'A';
  if(x[1]=='R'){mL(w,1);if(gQ.empty())gh=0;else{R&t=gQ.back();gh=t.b;t.b^=1;if(--t.n==0)gQ.pop_back();}}
  else{mR(w,1);if(gL.empty())gh=0;else{R&t=gL.back();gh=endb(t.b,t.n);if(--t.n==0)gL.pop_back();}}
  return true;}
// a long run may shrink to any length of its remainder: four ways of choosing are tried (always very long, always as short as
// possible, and the two mixtures by side); a tape counts as halting if one of them halts
static thread_local int FN=0,FL=0;                                // the tape is in the middle of a trip: gQ[0..FN-1] are still untouched, FL: left class
static void redraw(int pol,int m,int l){int k=gQ.size();static thread_local vector<int> rc;rc.assign(k+1,0);for(int i=0;i<k;i++)rc[i+1]=RT[rc[i]][ltr(gQ[i].n)]; // gQ[0] is the last run; rc[i]: class right of gQ[i]
  int cnt=0,tot=0;if(pol==5){int l2=l;for(int i=m;i--;){long n=gQ[i].n;if(n>=LO&&OKT[l2][rc[i]][n&3])tot++;l2=LT[l2][ltr(n)];}}
  for(int i=m;i--;){long&n=gQ[i].n;int a=ltr(n);if(n>=LO){bool ok=pol&&OKT[l][rc[i]][n&3];if(ok){cnt++;if(pol==2&&i>=4)ok=false;if(pol==3&&i<4)ok=false;if(pol==4&&cnt>1)ok=false;if(pol==5&&cnt<tot)ok=false;}n=(ok?LO:BIG)+(n&3);}l=LT[l][a];}}
// first trip: the choice is given by the bits of msk (bit j: the j-th run that may be short is short); later trips: policy pol
static int maskdraw(unsigned msk,int m,int l){int k=gQ.size(),cnt=0;static thread_local vector<int> rc;rc.assign(k+1,0);for(int i=0;i<k;i++)rc[i+1]=RT[rc[i]][ltr(gQ[i].n)];
  for(int i=m;i--;){long&n=gQ[i].n;int a=ltr(n);if(n>=LO){bool ok=OKT[l][rc[i]][n&3];if(ok){ok=msk>>min(cnt,31)&1;cnt++;}n=(ok?LO:BIG)+(n&3);}l=LT[l][a];}return cnt;}
// ---- jumps over counter cycles ----
// The first m runs (m even), all very long, count like m/2 ternary digits: as long as they do not carry out, nothing behind them is touched except
// run number m, which is one cell longer in some states.  jumpc() goes on to the trip that carries out of the longest such prefix.
static vector<unordered_set<u32>> CYC;
static void setl(const vector<long>&r){gL.clear();gQ.clear();gs=A;gh=0;int b=0;static thread_local vector<R> t;t.clear();for(size_t i=0;i<r.size();i++){long n=r[i];int q=b;if(i==0){n--;q=1;}if(n>0)t.push_back({q,n});b=b^((r[i]-1)&1);}for(int i=t.size();i--;)mR(t[i].b,t[i].n);}
static void getl(vector<long>&r){r.clear();for(int i=gQ.size();i--;)r.push_back(gQ[i].n);if(gQ.empty()||gQ.back().b!=1)r.insert(r.begin(),1);else r[0]++;}
static bool trip1(){do if(!gstep())return false;while(!(gs==A&&gL.empty()&&gh==0));return true;}
static void cycles(){CYC.assign(17,{});for(int m=2;m<=14;m+=2){vector<long> r(m+5,100001);r[0]=100003;r[m+4]=100;setl(r);trip1();int N=1;for(int i=0;i<m/2;i++)N*=3;for(int i=0;i<N;i++){getl(r);u32 c=0;for(int j=0;j<m;j++)c=c*4+(r[j]&3);CYC[m].insert(c);trip1();}}}
static void jumpc(){static thread_local vector<long> r;int k=gQ.size();if(k<3||gQ.back().n<400||gQ[k-2].n<400)return;getl(r);k=r.size();int bm=0;u32 c=0;bool odd=false,bo=false;
  for(int j=0;j+1<k&&j<14;j++){if(r[j]<400)break;c=c*4+(r[j]&3);odd^=r[j]&1;if(j&1&&CYC[j+1].count(c)){bm=j+1;bo=odd;}}
  if(!bm)return;bool mx=(r[0]&3)==3;for(int j=1;j<bm;j++)mx&=(r[j]&3)==1;if(mx)return;if(bo&&r[bm]<2)return;
  for(int j=0;j<bm;j++)r[j]=BIG+(j?1:3);if(bo)r[bm]--;setl(r);}
static thread_local bool DEEP=false;static thread_local int CN2=0; // a last run of 3 cells or less counts as bad, like a halt
static bool halts1(int trips,int pol,unsigned msk=~0u,bool use=false,int m2=-1){int tr=0;if(FN>0&&FN<=(int)gQ.size()){if(gQ[0].n<=3&&(gQ.size()>1||!gL.empty()))return true;if(use)maskdraw(msk,FN,FL);else redraw(pol,FN,FL);}
  for(long mv=0;mv<trips*120L&&tr<trips;mv++){if(gs==A&&gL.empty()&&gh==0&&(mv||!FN)){jumpc();if(gQ.size()>1&&gQ[0].n<=3)return true;if(!tr&&m2>=0)CN2=maskdraw(m2,gQ.size(),0);else redraw(pol,gQ.size(),0);tr++;}if(!gstep())return true;}return false;}
static int NPOL=6;
static void fresh(int st,const vector<int>&R){int m=R.size();while(m&&R[m-1]==BOT)m--;FN=0;FL=st/12;if(st/6%2)FN=m;else for(int i=0;i<m;i++)if(R[i]&64){FN=m-i-1;break;}}
static bool halts(int trips){static thread_local vector<R> l,q;l=gL;q=gQ;int s=gs,h=gh;auto back=[&](){gL=l;gQ=q;gs=s;gh=h;};
  int c=0;if(FN>0&&FN<=(int)gQ.size()){c=min(maskdraw(0,FN,FL),4);back();}
  if(DEEP){for(unsigned m=0;m<(1u<<c);m++){int n2=1;for(int m2=0;m2<n2;m2++)for(int p=0;p<NPOL;p++){back();CN2=0;if(halts1(trips,p,m,c>0,m2))return true;if(!m2&&!p)n2=1<<min(CN2,4);}}return false;}
  if(!c){for(int p=0;p<NPOL;p++){if(p)back();if(halts1(trips,p))return true;}return false;}
  for(unsigned m=0;m<(1u<<c);m++)for(int p=0;p<NPOL;p++){back();if(halts1(trips,p,m,true))return true;}return false;}

// ---- classes of words (letters '0'+length class) ----
struct Test{string pre;int st,h;vector<int> R;int trips;};      // letters behind the word, state, head cell, right stack (nearest first)
static vector<Test> TS; static const int HZN=400;
static bool outc(const string&res,const Test&t,int trips){gL.clear();gQ.clear();int b=1;
  for(int k=0;k<2;k++)for(char c:(k?t.pre:res)){long n=lg(c-'0');gL.push_back({b,n});b=endb(b,n);}
  for(int i=t.R.size();i--;)mR(sb(t.R[i]),lg(sn(t.R[i])));
  gs=t.st%1000%6;gh=t.h;fresh(t.st%1000,t.R);bool d=DEEP;DEEP=t.st>=1000;bool r=halts(trips);DEEP=d;return r;}
// the tests form a tree: a new test splits the one class that mixed two words up, and no other
struct TN{int ch[2];}; static vector<TN> TR0; static int root=-1;
struct Rc{string o;int par=-1,br=0;}; static unordered_map<string,Rc> RC; static bool outc(const string&,const Test&,int);
static const Rc&place(const string&res){Rc&r=RC[res];while(1){int c=r.par<0?root:TR0[r.par].ch[r.br];if(c<0)return r;int v=outc(res,TS[c],TS[c].trips);r.o.push_back(v?'1':'0');r.par=c;r.br=v;}}
static const string&row(const string&res){return place(res).o;}
static void grow(const Test&t,int par,int br){int i=TS.size();TS.push_back(t);TR0.push_back({{-1,-1}});if(par<0)root=i;else TR0[par].ch[br]=i;}
static bool learn(const string&a,const string&b,const Test&u){Rc x=place(a);{Rc y=place(b);if(x.par!=y.par||x.br!=y.br)return false;}grow(u,x.par,x.br);return true;}
static int LX=4;static long nwin=0;                              // below the exact window a length from LX on counts as long
static int lx(int n){return n>=LX?HU+(n&3):n;}static string lxw(string w){for(char&c:w)c=(char)('0'+lx(c-'0'));return w;}
struct Cl{string res;int d[32];}; static vector<Cl> CLS; static unordered_map<string,int> cid;
static int cadd(const string&res){string s=row(res);auto it=cid.find(s);if(it!=cid.end())return it->second;int id=CLS.size();cid[s]=id;Cl z;z.res=res;{string b=lxw(res);if(b!=res){if(row(b)==s)z.res=b;else for(size_t i=0;i<res.size();i++)if(b[i]!=z.res[i]){string y=z.res;y[i]=b[i];if(row(y)==s)z.res=y;}}}for(int&x:z.d)x=-1;CLS.push_back(z);return id;}
static int cstep(int q,int a){if(CLS[q].d[a]<0){int r=cadd(CLS[q].res+(char)('0'+a));CLS[q].d[a]=r;}return CLS[q].d[a];}
// left side w = beta * 64 + top run (0: blank); beta 0 = nothing below
struct Be{int q;string last,word;vector<string> mem;}; static vector<Be> be; static unordered_map<string,u32> bid; static unordered_map<u64,u32> gm;
static inline int top(u64 w){return w&63;}
// While exploring, every new merge of two words is tried at once in the place where it happens (state, head, a tape to the
// right that was seen there): if the two answer differently, the class is split before the merge is made.

static u64 mseed=88172645463325252ull;static u64 rnd(){mseed^=mseed<<13;mseed^=mseed>>7;mseed^=mseed<<17;return mseed;}static int FS=8;static bool PROBE=false;static int HP=80;static int cS,cH,cG;static u32 cQ;static long np0=0,np1=0,nf0=0,nf1=0;
static vector<int> wit(int g,u32 q);static bool sift(const string&X,const string&Y,bool ox,bool oy,const Test&t,int hz);
static u32 G(u64 w){auto it=gm.find(w);if(it!=gm.end())return it->second;
  Be x=be[w>>6];x.mem.clear();int t=norm(top(w));int q1=x.q,a=-1;x.last.push_back((char)t);x.word.push_back((char)('0'+sn(t)));
  if((int)x.last.size()>K0){a=sn((uc)x.last[0]);x.last=x.last.substr(1);x.q=cstep(q1,a);
   if(PROBE){string X=x.word.substr(0,x.word.size()-K0);Test u{x.word.substr(x.word.size()-K0),cS,cH,wit(cG,cQ),HP};bool ox=false,have=false;
    for(int k=0;k<6;k++){const string Y=CLS[x.q].res;if(X==Y)break;np0++;if(!have){ox=outc(X,u,HP);have=true;}bool oy=outc(Y,u,HP);if(ox==oy)break;np1++;
      if(!sift(X,Y,ox,oy,u,HP))break;int o=x.q;CLS[q1].d[a]=-1;x.q=cstep(q1,a);if(x.q==o)break;}}}
  const string xw=x.word;if((int)xw.size()>K0)x.word=CLS[x.q].res+xw.substr(xw.size()-K0);
  string k=to_string(x.q)+":"+x.last;auto i2=bid.find(k);u32 r;if(i2!=bid.end())r=i2->second;else{r=be.size();bid[k]=r;be.push_back(x);}
  {Be&y=be[r];if(xw!=y.word){if(y.mem.size()<12)y.mem.push_back(xw);else y.mem[(np0*7+w)%12]=xw;}}
  gm.emplace(w,r);return r;}

// ---- reachability ----
struct P{int st,h;u64 w;}; static vector<P> ps; static unordered_map<u64,u32> pid;
static u32 PI(int st,int h,u64 w){u64 k=(w<<10)|(st<<1)|h;auto it=pid.find(k);if(it!=pid.end())return it->second;u32 i=ps.size();ps.push_back({st,h,w});pid.emplace(k,i);return i;}
struct Out{unsigned short n,r0,r1;u32 p;};                        // the top of the right stack becomes n runs r0 (nearest), r1
struct Node{u32 p;int g;bool seen;vector<Out> outs;vector<u32> qs;}; // control p, top of the right stack g; qs: the frames below it
static vector<Node> nd; static unordered_map<u64,u32> nid;
static u32 NI(u32 p,int g){u64 k=((u64)p<<13)|g;auto it=nid.find(k);if(it!=nid.end())return it->second;u32 i=nd.size();nd.push_back({p,g,false,{},{}});nid.emplace(k,i);return i;}
// frame q = node + 1 at which the frame was opened (0: nothing below)
struct Fr{vector<pair<int,u32>> out;vector<u64> by;vector<u32> ret;vector<u64> rby;}; static vector<Fr> fr;
static vector<int> wit(int g,u32 q){vector<int> r;if(g!=BOT)r.push_back(g);for(int i=0;i<30&&q&&q<fr.size()&&!fr[q].out.empty();i++){auto&x=fr[q].out[0];if(x.first!=BOT)r.push_back(x.first);q=x.second;}return r;}
struct Fi{u32 m;int r1;u32 q;};static vector<Fi> ffirst;static u32 aQ;static bool ftry(u32 m,const vector<int>&r);static bool splitframe(u32 a,u32 b);
static Fr&FR(u32 q){if(fr.size()<=q)fr.resize(max((size_t)q+1,fr.size()*3/2));return fr[q];}
template<class T>struct Big{T*p=nullptr;size_t n=0;static const size_t CAPN=1100000000;void init(){if(!p)p=(T*)mmap(0,CAPN*sizeof(T),PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);if(p==MAP_FAILED){puts("mmap");exit(1);}}
  void clear(){init();madvise(p,CAPN*sizeof(T),MADV_DONTNEED);n=0;}void push_back(const T&x){p[n++]=x;}size_t size()const{return n;}T&operator[](size_t i){return p[i];}};
static Big<u64> wk;static Big<u32> wby,ord;                      // edge = node<<24 | frame; the edge it came from, type in the top two bits
struct Idx{vector<u32> t;size_t n=0,m=0;void clear(){vector<u32>().swap(t);t.assign(1<<16,~0u);n=0;m=(1<<16)-1;}
  u32 find(u64 k){size_t i=Tab::h(k)&m;while(t[i]!=~0u){if(wk[t[i]]==k)return t[i];i=(i+1)&m;}return ~0u;}
  bool ins(u64 k,u32 id){size_t i=Tab::h(k)&m;while(t[i]!=~0u){if(wk[t[i]]==k)return false;i=(i+1)&m;}t[i]=id;if(++n*4>m*3){vector<u32>().swap(t);m=m*2+1;t.assign(m+1,~0u);for(size_t j=0;j<wk.size();j++){size_t z=Tab::h(wk[j])&m;while(t[z]!=~0u)z=(z+1)&m;t[z]=j;}size_t z=Tab::h(k)&m;while(t[z]!=~0u)z=(z+1)&m;t[z]=id;}return true;}};
static Idx TR; static Tab T1,T2;                                             // edges, (frame, continuation), (frame, exit)

static void add(u32 n,u32 q,u64 by){u64 k=((u64)n<<24)|q;if(TR.ins(k,(u32)wk.size())){wk.push_back(k);wby.push_back(by==~0ull?~0u:(u32)(by>>62)<<30|TR.find(by&((1ull<<62)-1)));}}
static u64 byk(size_t i){u32 b=wby[i];return b==~0u?~0ull:((u64)(b>>30)<<62)|wk[b&0x3fffffff];}
static const u64 RET=1ull<<62,PUSH=2ull<<62,KM=(1ull<<62)-1;
static int FM=0; static unordered_map<u64,u32> fid;
// frames: one for every (control, run) that opened one, or coarser
// frames are told apart by a key that starts coarse (state, head, new run) and is refined only where a false halt asks for it
static unordered_set<u64> SPL; static const int NLEV=4000; static vector<u32> fmemo;
static u64 mix(u64 a,u64 b){return Tab::h(a*0x9E3779B97F4A7C15ull^(b+0x1234567)*0xD6E8FEB86659FD93ull);}
static const char*TF=nullptr;
struct Fk{int st,h,r0,tp;string last,res;};                     // what a frame is told apart by: state, head, new run, top run on the left, last runs, word of the class
static Fk fk(u32 p,int r0){u64 w=ps[p].w;const Be&x=be[w>>6];return {ps[p].st,ps[p].h,r0,top(w),x.last,CLS[x.q].res};}
static u64 fkey(const Fk&z,int lev,bool&more){u64 k=mix(z.st*2+z.h,z.r0);more=true;const string*r=nullptr;
  for(int l=1;l<=lev;l++){u64 v=0;if(l==1)v=z.tp;else if(l==2){for(char c:z.last)v=v*67+(uc)c+1;}else{if(!r)r=&row(z.res);size_t i=l-3;if(i>=r->size()){more=false;break;}v=(*r)[i];}
    k=mix(k,v*64+l);}return k;}
static u32 frame(u32 p,int r0,int r1,u32 m){(void)r1;if(!FM)return m+1;if(fmemo.size()<=m)fmemo.resize(max((size_t)m+1,fmemo.size()*3/2),0);if(fmemo[m])return fmemo[m];
  u32 f=0;for(int t=0;t<6;t++){bool more;u64 k=0;const Fk z=fk(p,r0);for(int l=0;l<NLEV;l++){k=fkey(z,l,more);if(!more||!SPL.count(k))break;}
    auto it=fid.find(k);if(it==fid.end()){f=fid.size()+1;fid.emplace(k,f);if(ffirst.size()<=f)ffirst.resize(f+1000);ffirst[f]={m,r1,aQ};break;}
    f=it->second;if(!PROBE||(!t&&rnd()%FS))break;Fi a=ffirst[f];if(a.m==m)break;nf0++;auto x=wit(r1,aQ),y=wit(a.r1,a.q);
    if(ftry(m,x)==ftry(a.m,x)&&(x==y||ftry(m,y)==ftry(a.m,y)))break;nf1++;if(!splitframe(m,a.m))break;}
  return fmemo[m]=f;}
static string enc(const string&w){string o=".";for(char c:w)o+=(char)(c<48?c+48:c);return o;}
static void logl(const string&l){if(TF){FILE*o=fopen(TF,"a");fputs((to_string(getpid())+" "+l+"\n").c_str(),o);fclose(o);}}
static bool splitkeys(const Fk&a,const Fk&b){bool m1,m2;for(int l=0;l<NLEV;l++){u64 x=fkey(a,l,m1),y=fkey(b,l,m2);if(x!=y)return true;if(!m1)return false;SPL.insert(x);}return false;}
static bool splitframe(u32 a,u32 b){Fk x=fk(nd[a].p,nd[a].g),y=fk(nd[b].p,nd[b].g);size_t n=SPL.size();if(!splitkeys(x,y)){puts("    frames equal");return false;}
  if(SPL.size()==n)return true;
  char z[200];snprintf(z,200,"F %d %d %d %d %d",x.st,x.h,x.r0,x.tp,y.tp);string l=z;for(const string*w:{&x.last,&y.last}){l+=" "+to_string(w->size());for(char c:*w)l+=" "+to_string((int)c);}logl(l+" "+x.res+". "+y.res+".");return true;}
static void apply(u32 n,u32 q,Out o){u64 k=((u64)n<<24)|q;
  if(o.n==1)add(NI(o.p,o.r0),q,k);
  else if(o.n==0){if(!T2.ins(((u64)q<<32)|o.p))return;FR(q).ret.push_back(o.p);fr[q].rby.push_back(k);for(size_t i=0;i<fr[q].out.size();i++){auto x=fr[q].out[i];add(NI(o.p,x.first),x.second,k|RET);}}
  else{aQ=q;u32 m=NI(o.p,o.r0),f=frame(o.p,o.r0,o.r1,m);if(T1.ins(((u64)f<<37)|((u64)o.r1<<24)|q)){FR(f).out.push_back({o.r1,q});fr[f].by.push_back(k);for(size_t i=0;i<fr[f].ret.size();i++)add(NI(fr[f].ret[i],o.r1),q,fr[f].rby[i]|RET);}
    add(m,f,k|PUSH);}}
static void addout(u32 n,Out o){nd[n].outs.push_back(o);for(size_t i=0;i<nd[n].qs.size();i++)apply(n,nd[n].qs[i],o);}
struct Wt{u32 n;int st,h;Out o;}; struct Un{vector<u64> d;unordered_set<u64> s;vector<Wt> wait;}; static vector<Un> un;
static Un&UN(u32 b){if(un.size()<=b)un.resize(max((size_t)b+1,un.size()*3/2));return un[b];}
static vector<pair<u32,Out>> pend;                               // successors found while a node is being explored
static bool EXPL=false; static bool halted=false;
static void give(u32 n,Out o){if(EXPL)pend.push_back({n,o});else addout(n,o);}
static void under(u32 b,u64 w){Un&u=UN(b);if(!u.s.insert(w).second)return;u.d.push_back(w);for(size_t i=0;i<un[b].wait.size();i++){Wt x=un[b].wait[i];x.o.p=PI(x.st,x.h,w);give(x.n,x.o);}}
static u64 settop(u64 w,int s){return (w&~63ull)|s;}
static u64 pushrun(u64 w,int s){if(!top(w))return s;u32 b=G(w);under(b,w);return ((u64)b<<6)|s;}
static u64 pushL(u64 w,int b,int n){if(top(w)){int t=top(w);if(endb(sb(t),sn(t))!=b)return settop(w,S(sb(t),cls(sn(t)+n)));}else if(b==0){if(n==1)return w;b=1;n=dec(n);}return pushrun(w,S(b,n));}
// one move from (control, g): successors in sx; those that uncover beta go to ux
struct Sx{int st,h;u64 w;Out o;}; static vector<Sx> sx,ux;
static int pushR(int g,int b,int n,Out*o,bool fr){int e=endb(b,n);typedef unsigned short us;
  if(g!=BOT){if(sb(g)!=e)o[0]={1,(us)(S(b,cls(n+sn(g)))|(g&~63)),0,0};else o[0]={2,(us)(S(b,n)|above(g,fr)),(us)g,0};return 1;}
  if(e==0){if(n==1){o[0]={1,BOT,0,0};return 1;}n=dec(n);}
  o[0]={2,(us)(S(b,n)|above(BOT,fr)),BOT,0};return 1;}
static void move0(const P p,int g){sx.clear();ux.clear();typedef unsigned short us;int st=p.st%6,fr=p.st/6%2,rg=p.st/12,h=p.h;u64 w=p.w;int t=top(w);
  auto ct=[&](int s,int f){return s+6*f+12*rg;};
  if(fr&&g!=BOT){                              // the head reaches a run for the first time in this trip: its length is chosen now
    int n=sn(g);auto put=[&](int m){sx.push_back({st+12*LT[rg][ltr(n)],h,w,{1,(us)(S(sb(g),m)|(g&~127)|64),0,0}});};
    if(n<=3&&rcl(g)==0&&w){halted=true;return;}
    if(n<LO){put(n);return;}
    put(HU+(n&3));if(OKT[rg][rcl(g)][n&3])put(LO+(n&3));
    return;}
  Out o[2];
  if(st==A&&g!=BOT&&sb(g)!=h&&sn(g)>=4){int n=sn(g),k=n&~3,r=n&3;Out o{(us)(r?1:0),(us)(r?(S(sb(g),r)|(g&~63)):0),0,0};
    sx.push_back({ct(A,r?fr:(g&64?1:0)),h,pushL(w,1-h,k),o});return;}
  if(((st==B&&h==0)||(st==C&&h==1))&&t&&endb(sb(t),sn(t))==1-h&&sn(t)>=2){int n=sn(t),k=n&~1,r=n&1;int m=pushR(g,h,k,o,fr);
    for(int i=0;i<m;i++){int f=o[i].n==2?0:fr;if(r)sx.push_back({ct(st,f),h,settop(w,S(sb(t),1)),o[i]});else ux.push_back({ct(st,f),h,w,o[i]});}return;}
  const char*x=M+7*st+3*h;if(x[2]=='-'){halted=true;return;}
  int wr=x[0]-'0',s2=x[2]-'A';
  if(x[1]=='R'){u64 w2=pushL(w,wr,1);
    if(g==BOT){sx.push_back({ct(s2,fr),0,w2,{1,BOT,0,0}});return;}
    int b=sb(g),n=sn(g);
    if(n==1)sx.push_back({ct(s2,g&64?1:0),b,w2,{0,0,0,0}});
    else for(int c:{dec(n),n==HU?HU-1:0})if(c)sx.push_back({ct(s2,fr),b,w2,{1,(us)(S(1-b,c)|(g&~63)),0,0}});
  }else{int m=pushR(g,wr,1,o,fr);
    for(int i=0;i<m;i++){int f=o[i].n==2?0:fr;if(!t){sx.push_back({ct(s2,f),0,w,o[i]});continue;}
      int n=sn(t),e=endb(sb(t),n);
      if(n==1)ux.push_back({ct(s2,f),e,w,o[i]});
      else for(int c:{dec(n),n==HU?HU-1:0})if(c)sx.push_back({ct(s2,f),e,settop(w,S(sb(t),c)),o[i]});}}
}
static const int TRIP=A+6;                                  // a trip starts: every run counts as untouched
static inline int tst(int st,int h,u64 w){return st%6==A&&h==0&&w==0?TRIP:st;}
static void move(const P p,int g){move0(p,g);if(p.st/6%2&&g!=BOT)return;for(auto&x:sx)x.st=tst(x.st,x.h,x.w);}
static void explore(u32 n){P p=ps[nd[n].p];int g=nd[n].g;nd[n].seen=true;EXPL=true;pend.clear();
  for(int ch=0;;ch++){cS=p.st;cH=p.h;cG=g;move(p,g);if(halted)break;
    if(ch<300&&ux.empty()&&sx.size()==1&&sx[0].o.n==1){p={sx[0].st,sx[0].h,sx[0].w};g=sx[0].o.r0;continue;}
    for(auto&x:sx){x.o.p=PI(x.st,x.h,x.w);pend.push_back({n,x.o});}
    for(auto&x:ux){u32 b=x.w>>6;if(b==0){x.o.p=PI(tst(x.st,x.h,0),x.h,0);pend.push_back({n,x.o});continue;}
      UN(b).wait.push_back({n,x.st,x.h,x.o});for(size_t i=0;i<un[b].d.size();i++){x.o.p=PI(x.st,x.h,un[b].d[i]);pend.push_back({n,x.o});}}
    break;}
  EXPL=false;auto q=pend;for(auto&z:q)addout(z.first,z.second);}

// ---- walking back from a halt ----
struct Cell{bool known;int r;u32 q;Cell*up;size_t t=~0ull;}; typedef Cell*Ctx;     // the runs below the top of the right stack; q: frame of that run
static vector<Cell*> pool; static Ctx cell(bool k,int r,u32 q,Ctx up){pool.push_back(new Cell{k,r,q,up,~0ull});return pool.back();}
static vector<int> rst(int g,Ctx c){vector<int> r;if(g!=BOT)r.push_back(g);for(;c&&c->known;c=c->up)if(c->r!=BOT)r.push_back(c->r);return r;}
static void setup(P p,int g,Ctx c){gL.clear();gQ.clear();int b=1;for(char x:be[p.w>>6].word){long n=lg(x-'0');gL.push_back({b,n});b=endb(b,n);}
  if(top(p.w))gL.push_back({sb(top(p.w)),lg(sn(top(p.w)))});auto r=rst(g,c);for(int i=r.size();i--;)mR(sb(r[i]),lg(sn(r[i])));gs=p.st%6;gh=p.h;fresh(p.st,r);}
static bool ftry(u32 m,const vector<int>&c){P p=ps[nd[m].p];setup(p,BOT,nullptr);{vector<int> z;if(nd[m].g!=BOT)z.push_back(nd[m].g);z.insert(z.end(),c.begin(),c.end());fresh(p.st,z);}gQ.clear();for(int i=c.size();i--;)mR(sb(c[i]),lg(sn(c[i])));int g=nd[m].g;if(g!=BOT)mR(sb(g),lg(sn(g)));return halts(HP);}
static bool conc(P p,int g,Ctx c){setup(p,g,c);return halts(HZN);}
static string show(P p,int g,Ctx c){string z(1,(char)('A'+p.st%6));z+="/"+to_string(p.st/6);z+=to_string(p.h)+" <";for(char x:be[p.w>>6].word)z+=to_string(x-'0')+" ";z+="> "+to_string(sn(top(p.w)))+" ["+to_string(p.h)+"]";for(int x:rst(g,c))z+=" "+to_string(sn(x));return z;}
static bool sift(const string&X,const string&Y,bool ox,bool oy,const Test&t,int hz){
  for(int s=0;s<2;s++){const string&W=s?Y:X;int q=0;bool f=s?oy:ox;
    for(size_t i=0;i<W.size();i++){int q2=cstep(q,W[i]-'0');Test u=t;u.pre=W.substr(i+1)+t.pre;bool r=outc(CLS[q2].res,u,hz);
      if(r!=f){int a=1,b=hz;const string big=f?CLS[q].res+W[i]:CLS[q2].res;while(a<b){int m=(a+b)/2;if(outc(big,u,m))b=m;else a=m+1;}u.trips=min(hz,2*a+5);
        if(!learn(CLS[q2].res,CLS[q].res+W[i],u)){if(!PROBE)puts("    already apart");return true;}
        {string l="T "+CLS[q2].res+". "+CLS[q].res+W[i]+". "+u.pre+". "+to_string(u.st)+" "+to_string(u.h)+" "+to_string(u.trips)+" "+to_string(u.R.size());for(int x:u.R)l+=" "+to_string(x);logl(l);}
        if(!PROBE)printf("    test %zu\n",TS.size());return true;}
      q=q2;f=r;}}
  if(!PROBE)puts("    no split found");return false;}
static bool split(P p,int g,Ctx c,P n,int g2,Ctx c2){
  printf("    %s\n    %s  <- halts\n",show(p,g,c).c_str(),show(n,g2,c2).c_str());
  Test t{"",n.st+(DEEP?1000:0),n.h,rst(g2,c2),HZN};string X,Y;bool ox=false,oy=false;u32 bx=p.w>>6;
  for(int way=0;way<2&&ox==oy;way++){t.pre="";
    if(way==0){if(!(top(p.w)&&(n.w>>6)&&G(p.w)==(n.w>>6)))continue;    // a run was laid down: the summary of what is below it changed
      X=be[bx].word+(char)('0'+sn(norm(top(p.w))));Y=be[n.w>>6].word;t.pre=string(1,(char)('0'+sn(norm(top(n.w)))));}
    else{if(bx==0||!top(n.w)||G(n.w)!=bx)continue;X=be[bx].word;Y=be[n.w>>6].word+(char)('0'+sn(norm(top(n.w))));}  // a summary was opened
    ox=outc(X,t,HZN);oy=outc(Y,t,HZN);}
  if(ox==oy){puts(DEEP?"    no difference between the two words, deep":"    no difference, shallow");return false;}
  if((int)X.size()<=K0){puts("    short word");return false;}t.pre=X.substr(X.size()-K0)+t.pre;X=X.substr(0,X.size()-K0);Y=Y.substr(0,Y.size()-K0);
  ox=outc(X,t,HZN);oy=outc(Y,t,HZN);if(ox==oy){nwin++;puts("    window too short: an exact length further left matters");return false;}
  return sift(X,Y,ox,oy,t,HZN);}

// a random other word of the same summary, tried in the place where the summary is used
static long nm0=0,nm1=0;
static void member(u32 n,u32 q){P p=ps[nd[n].p];const Be&x=be[p.w>>6];if(x.mem.empty()||!top(p.w)||(int)x.word.size()<=K0)return;const string&X=x.mem[rnd()%x.mem.size()];if((int)X.size()<=K0)return;
  Test u{X.substr(X.size()-K0)+(char)('0'+sn(norm(top(p.w)))),p.st,p.h,wit(nd[n].g,q),HP};string X1=X.substr(0,X.size()-K0),Y1=x.word.substr(0,x.word.size()-K0);if(X1==Y1)return;
  nm0++;bool a=outc(X1,u,HP),b=outc(Y1,u,HP);if(a==b)return;nm1++;sift(X1,Y1,a,b,u,HP);}
struct It{u32 n;Ctx c;u32 m1,m2;};
static bool refine(size_t wi){for(auto*p:pool)delete p;pool.clear();size_t at=wi;
  auto find=[&](u64 k){at=TR.find(k);if(at==~0u)abort();return byk(at);};
  vector<It> path;u32 m1=0,m2=0;u64 k=wk[wi];Ctx c=(k&0xffffff)?cell(false,0,0,nullptr):nullptr;
  while(1){u32 n=k>>24,q=k&0xffffff;int g=nd[n].g;path.push_back({n,c,m1,m2});if(path.size()>1&&(m1||path.size()%300==0)&&!conc(ps[nd[n].p],g,c))break;m1=m2=0;if(path.size()>100000){puts("  way too long");return false;}
    u64 b=find(k);if(b==~0ull)break;
    if(b>>62==1){c=cell(true,g,q,c);c->t=at;k=b&KM;}
    else if(b>>62==2){
      if(!c->known){u32 y=(b&KM)>>24;int r1=-1;for(auto&o:nd[y].outs)if(o.n==2&&NI(o.p,o.r0)==n&&frame(o.p,o.r0,o.r1,n)==q){r1=o.r1;break;}if(r1<0){puts("  opener not found");return false;}
        u32 qy=b&0xffffff;c->known=true;c->r=r1;c->q=qy;c->up=qy?cell(false,0,0,nullptr):nullptr;k=b&KM;c=c->up;}
      else{auto opens=[&](u32 y){for(auto&o:nd[y].outs)if(o.n==2&&o.r1==c->r&&NI(o.p,o.r0)==n)return true;return false;};
        // the opener with this very continuation: the recorded one, else any; else the frame was mixed up
        u64 pk=~0ull;if((b&0xffffff)==c->q&&opens((b&KM)>>24))pk=b&KM;
        else for(size_t i=0;i<min(wk.size(),c->t)&&pk==~0ull;i++)if((wk[i]&0xffffff)==c->q&&nd[wk[i]>>24].seen&&opens(wk[i]>>24))pk=wk[i];
        if(c->t<wk.size())at=c->t;if(pk!=~0ull){k=pk;c=c->up;continue;}
        
        size_t j=0;while(j<fr[q].out.size()&&!(fr[q].out[j].first==c->r&&fr[q].out[j].second==c->q))j++;if(j==fr[q].out.size()){puts("  continuation not found");return false;}k=fr[q].by[j];m1=n;for(auto&o:nd[(k&KM)>>24].outs)if(o.n==2&&o.r1==c->r){u32 z=NI(o.p,o.r0);if(z!=n&&frame(o.p,o.r0,o.r1,z)==q){m2=z;break;}}c=c->up;}}
    else k=b;}
  for(size_t i=0;i<path.size();i++){P p=ps[nd[path[i].n].p];int g=nd[path[i].n].g;c=path[i].c;if(conc(p,g,c))continue;
    printf("  halt; way of %zu entries, %zu back:\n",path.size(),i);
    for(int j=0;j<400;j++){EXPL=true;pend.clear();move(p,g);halted=false;EXPL=false;
      if(ux.empty()&&sx.size()==1&&sx[0].o.n==1){P p2{sx[0].st,sx[0].h,sx[0].w};int g2=sx[0].o.r0;if(conc(p2,g2,c))return split(p,g,c,p2,g2,c);p=p2;g=g2;continue;}
      break;}
    if(path[i].m1){printf("    %s\n    %s  <- halts, other frame\n",show(ps[nd[path[i].n].p],nd[path[i].n].g,path[i].c).c_str(),show(ps[nd[path[i-1].n].p],nd[path[i-1].n].g,path[i-1].c).c_str());if(!path[i].m2){puts("no m2");return false;}return splitframe(path[i].m1,path[i].m2);}
    if(!i){puts("  lost in the last steps");return false;}
    return split(p,g,c,ps[nd[path[i-1].n].p],nd[path[i-1].n].g,path[i-1].c);}
  puts("  the start itself halts");return false;}
static int dry=0,ND=0;static mt19937_64 rng;
static void selftest(){mt19937 g(5);long bad=0,n=0,jj=0;cycles();for(int t=0;t<30000;t++){int m=2*(1+g()%4),e=1+g()%4;auto it=CYC[m].begin();advance(it,g()%CYC[m].size());u32 c=*it;vector<long> r;for(int j=0;j<m;j++)r.push_back(100000+((c>>2*(m-1-j))&3));for(int i=0;i<e;i++)r.push_back(2+g()%12);
    // make the total parity right: sum + number of runs is odd
    long s=r.size();for(long x:r)s+=x;if(s%2==0)r.back()++;setl(r);jumpc();vector<long> a,b;getl(a);bool f=false;setl(r);for(int i=0;i<4000;i++){getl(b);bool same=a.size()==b.size();for(size_t j=0;same&&j<a.size();j++)same=a[j]<400?a[j]==b[j]:(b[j]>=400&&(a[j]-b[j])%4==0);if(same){f=true;jj+=i>0;break;}if(!trip1())break;}
    n++;if(!f){if(bad++<4){for(long x:r)printf("%ld ",x);printf(" jump:");for(long x:a)printf(" %ld",x);puts("");}}}
  printf("jump test: %ld tapes, %ld with a jump, %ld bad\n",n,jj,bad);}
int main(int c,char**v){if(c==2){selftest();return 0;}if(getenv("FM"))FM=atoi(getenv("FM"));K0=atoi(v[1]);LO=atoi(v[2]);if(getenv("CTX"))CW=atoi(getenv("CTX"));{ifstream f(getenv("CXF")?getenv("CXF"):("ctx"+to_string(CW)).c_str());string l;while(getline(f,l))CX.insert(l.substr(0,l.find(' ')));}rules();cycles();CAP=LO+atoi(v[3])+3;double lim=atof(v[4]);if(getenv("NPOL"))NPOL=atoi(getenv("NPOL"));if(getenv("HP"))HP=atoi(getenv("HP"));if(getenv("FS"))FS=atoi(getenv("FS"));if(getenv("LX"))LX=atoi(getenv("LX"));const size_t MAXE=getenv("MAXE")?atol(getenv("MAXE")):1000000000;const bool PB=getenv("PB")!=nullptr;const int RO=getenv("RO")?atoi(getenv("RO")):0;if(c>5&&strcmp(v[5],"-"))TF=v[5];int start=c>6?v[6][0]-'A':A;
  long pos=0;int me=getpid();
  auto load=[&](){if(!TF)return;FILE*f=fopen(TF,"r");if(!f)return;fseek(f,pos,SEEK_SET);string all;char b[65536];size_t n;while((n=fread(b,1,65536,f))>0)all.append(b,n);fclose(f);size_t e=all.rfind('\n');if(e==string::npos)return;all.resize(e+1);pos+=e+1;
    istringstream is(all);string l;while(getline(is,l)){istringstream z(l);int pid;string t,x,y;z>>pid>>t;if(pid==me)continue;
      if(t=="T"){Test u;string p;size_t k;z>>x>>y>>p>>u.st>>u.h>>u.trips>>k;for(string*w:{&x,&y,&p})w->pop_back();u.pre=p;u.R.resize(k);for(int&q:u.R)z>>q;learn(x,y,u);}
      else{Fk a,b;z>>a.st>>a.h>>a.r0>>a.tp>>b.tp;b.st=a.st;b.h=a.h;b.r0=a.r0;for(Fk*w:{&a,&b}){size_t k;z>>k;int c;while(k--){z>>c;w->last.push_back((char)c);}}z>>a.res>>b.res;a.res.pop_back();b.res.pop_back();splitkeys(a,b);}}};
  clock_t T0=clock();
  for(;;){load();be.clear();bid.clear();gm.clear();CLS.clear();cid.clear();ps.clear();pid.clear();nd.clear();nid.clear();fr.clear();TR.clear();T1.clear();T2.clear();wk.clear();wby.clear();ord.clear();un.clear();halted=false;fid.clear();fmemo.clear();
    clock_t t0=clock();cadd("");be.push_back({0,"",""});add(NI(PI(start+6,0,0),BOT),0,~0ull);size_t hd=0,stopat=0;bool out=false;vector<size_t> hl;const int HN=getenv("HN")?atoi(getenv("HN")):400;
    rng.seed(time(0)+getpid());mseed=rng()|1;
    for(;hd<wk.size();hd++){while(ord.size()<wk.size())ord.push_back(ord.size());if(RO){size_t span=wk.size()-hd;if(RO==2){swap(ord[hd],ord[hd+rng()%span]);}else{size_t w=(size_t)(span*(1-sqrt((rng()%1000000)/1e6)));swap(ord[hd],ord[hd+min(w,span-1)]);}}size_t cur=ord[hd];u64 k=wk[cur];u32 n=k>>24,q=k&0xffffff;
      PROBE=PB;cQ=q;if(PB&&rnd()%(nd[n].seen?64:3)==0)member(n,q);if(!nd[n].seen){explore(n);if(halted){halted=false;if(hl.empty())stopat=hd+hd+100000;hl.push_back(cur);}}
      if(!hl.empty()&&hd>stopat)break;
      nd[n].qs.push_back(q);for(size_t i=0,m=nd[n].outs.size();i<m;i++)apply(n,q,nd[n].outs[i]);
      if(wk.size()>MAXE){out=true;break;}if(nd.size()>=(1u<<24)-1){puts("too many nodes");out=true;break;}
      if(hd%10000000==9999999){size_t es=0,ws=0;for(auto&z:un){es+=z.d.size();ws+=z.wait.size();}size_t os=0,qs=0,sn=0;for(auto&z:nd){os+=z.outs.size();qs+=z.qs.size();sn+=z.seen;}printf("halts %zu seen %zu outs %zu preds %zu waits %zu frames %zu tests %zu; ",hl.size(),sn,os,es,ws,fid.size(),TS.size());printf("%zuM of %zuM edges, nodes %zu, controls %zu, classes %zu, summaries %zu\n",hd/1000000,wk.size()/1000000,nd.size(),ps.size(),CLS.size(),be.size());fflush(stdout);}
      if(hd%1000000==0&&(clock()-T0)/1e6>lim){out=true;break;}}
    PROBE=false;printf("member %ld split %ld; ",nm0,nm1);printf("probes: words %ld split %ld, frames %ld split %ld\n",np0,np1,nf0,nf1);printf("K0 %d LO %d CAP %d, %zu tests: %s; %zu edges, %zu nodes, %zu controls, %zu classes, %zu summaries, %.1f s\n",K0,LO,CAP,TS.size(),hl.size()?"a halt is in the set":out?"not finished":"CLOSED, NO HALT",wk.size(),nd.size(),ps.size(),CLS.size(),be.size(),(clock()-t0)/1e6);fflush(stdout);
    if(hl.empty())break;int good=0;{size_t m=hl.size();if((int)m>HN){vector<size_t> h2;for(int z=0;z<HN;z++)h2.push_back(hl[(size_t)((double)z*m/HN)]);hl.swap(h2);}printf("  %zu halts\n",m);}for(size_t x:hl){DEEP=false;if(refine(x))good++;else{DEEP=true;if(refine(x)){good++;ND++;}DEEP=false;}}printf("  deep splits so far %d\n",ND);{static size_t a0=0,b0=0;printf("  batch %zu halts: %zu new tests, %zu new frame splits\n",hl.size(),TS.size()-a0,SPL.size()-b0);a0=TS.size();b0=SPL.size();}halted=false;if(good)dry=0;else if(++dry>=5)break;
    if((clock()-T0)/1e6>lim)break;}
}
