// A closed set of configurations for 1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---, both sides summarised.
//
// The tape is a list of maximal runs of alternating cells; a length below LO is exact, from LO on only its length mod 4 is
// kept, and such a run may become short at any moment.  On each side of the head the nearest run is kept; the runs beyond
// it only as a state of an automaton (class of the word, last K runs).  A state is uncovered by trying every (state, run)
// that was ever pushed into it.  So the set found is closed under the machine WHATEVER the automata are.  If it contains no
// halt the machine never halts.  The classes come from tests; a halt in the set yields a new test (or an honest failure).
//   g++ -O2 -std=c++17 -o both_sides both_sides.cpp
//   ./both_sides KL KR LO SECONDS TESTFILE [START]     (TESTFILE may be new; tests found are added to it)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef unsigned char uc;
static const char*M="1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---";
enum{A,B,C,D,E,F};
static int LO,KK[2]; static const int NO=63;                      // NO: nearest run used up, the next one must be uncovered
static inline int S(int b,int n){return b*32+n;} static inline int sb(int s){return s>>5;} static inline int sn(int s){return s&31;}
static inline int cl(long n){return n<LO?n:LO+(n&3);}
static inline int endb(int b,long n){return b^((n-1)&1);}
// plain simulation
struct R{int b;long n;}; static vector<R> gL,gQ; static int gh,gs; static const long BIG=1000;
static inline long lg(int n){return n>=LO?BIG+(n&3):n;}
static inline void gro(long&n){if(n>=LO&&n<BIG/2)n=BIG+(n&3);}      // a run that becomes long is taken as very long at once
static void mL(int b,long n){if(!gL.empty()){R&t=gL.back();if(endb(t.b,t.n)!=b){t.n+=n;gro(t.n);return;}}else if(b==0){n--;b=1;if(!n)return;}gL.push_back({b,n});}
static void mR(int b,long n){int e=endb(b,n);if(!gQ.empty()){R&t=gQ.back();if(t.b!=e){t.b=b;t.n+=n;gro(t.n);return;}}else if(e==0){if(--n==0)return;}gQ.push_back({b,n});}
static bool gstep(){
  if(gs==A&&!gQ.empty()&&gQ.back().b!=gh&&gQ.back().n>=4){R&r=gQ.back();long k=r.n&~3L;r.n-=k;if(!r.n)gQ.pop_back();mL(1-gh,k);return true;}
  if(((gs==B&&gh==0)||(gs==C&&gh==1))&&!gL.empty()){R&r=gL.back();if(endb(r.b,r.n)==1-gh&&r.n>=2){long k=r.n&~1L;r.n-=k;if(!r.n)gL.pop_back();mR(gh,k);return true;}}
  const char*x=M+7*gs+3*gh;if(x[2]=='-')return false;int w=x[0]-'0';gs=x[2]-'A';
  if(x[1]=='R'){mL(w,1);if(gQ.empty())gh=0;else{R&t=gQ.back();gh=t.b;t.b^=1;if(--t.n==0)gQ.pop_back();}}
  else{mR(w,1);if(gL.empty())gh=0;else{R&t=gL.back();gh=endb(t.b,t.n);if(--t.n==0)gL.pop_back();}}
  return true;}
static long HM=400000;                                           // moves tried when a halt is traced back
// words: far run first, on both sides
static long sim(const string&l,int st,int h,const string&r,long mv){gL.clear();gQ.clear();for(char c:l)mL(sb(c),lg(sn(c)));for(char c:r)mR(sb(c),lg(sn(c)));gs=st;gh=h;
  for(long i=0;i<mv;i++)if(!gstep())return i;return -1;}
struct Test{int st,h;string near,other;long mv;};                // word+near on this side, other on the other side
static vector<Test> TS[2];
static unordered_map<string,string> RC[2];
static const string&row(int d,const string&w){string&o=RC[d][w];while(o.size()<TS[d].size()){auto&t=TS[d][o.size()];string x=w+t.near;o.push_back((d?sim(t.other,t.st,t.h,x,t.mv):sim(x,t.st,t.h,t.other,t.mv))>=0?'1':'0');}return o;}
struct Be{string w,last;uc e;unordered_map<int,u32> d;vector<pair<u32,uc>> in;vector<u32> wait;}; static vector<Be> be[2]; static unordered_map<string,u32> bid[2];
static u32 mk(int d,const string&w){string k=row(d,w);k+='|';string la=w.size()>(size_t)KK[d]?w.substr(w.size()-KK[d]):w;k+=la;int e=w.empty()?2:(d?sb(w.back()):endb(sb(w.back()),sn(w.back())));k+=(char)('0'+e);
  auto it=bid[d].find(k);if(it!=bid[d].end())return it->second;u32 i=be[d].size();bid[d][k]=i;Be x;x.w=w;x.last=la;x.e=e;be[d].push_back(x);return i;}
struct Cf{u32 b[2];uc t[2];uc st,h;};                            // t: nearest run, 0 = blank (then b=0), NO = to uncover
static u64 pk(const Cf&c){return (u64)c.b[0]<<40|(u64)c.b[1]<<16|(u64)c.t[0]<<10|(u64)c.t[1]<<4|c.st<<1|c.h;}
static Cf up(u64 k){Cf c;c.b[0]=k>>40;c.b[1]=(k>>16)&0xffffff;c.t[0]=(k>>10)&63;c.t[1]=(k>>4)&63;c.st=(k>>1)&7;c.h=k&1;return c;}
struct Tab{vector<u64> t;size_t n,m;void clear(){t.assign(1<<16,~0ull);n=0;m=(1<<16)-1;}
  static u64 h(u64 x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;return x^(x>>32);}
  bool ins(u64 k){size_t i=h(k)&m;while(t[i]!=~0ull){if(t[i]==k)return false;i=(i+1)&m;}t[i]=k;if(++n*10>m*7){vector<u64> o;o.swap(t);m=m*2+1;t.assign(m+1,~0ull);for(u64 k:o)if(k!=~0ull){size_t i=h(k)&m;while(t[i]!=~0ull)i=(i+1)&m;t[i]=k;}}return true;}};
static Tab TB; static vector<u64> wk; static vector<u32> par;
static void add(const Cf&c,u32 p){u64 k=pk(c);if(TB.ins(k)){wk.push_back(k);par.push_back(p);}}
// pushing run s on state b of side d
static u32 delta(int d,u32 b,int s){auto it=be[d][b].d.find(s);if(it!=be[d][b].d.end())return it->second;string w=be[d][b].w+(char)s;u32 r=mk(d,w);be[d][b].d[s]=r;
  be[d][r].in.push_back({b,(uc)s});for(size_t i=0;i<be[d][r].wait.size();i++){Cf c=up(wk[be[d][r].wait[i]]);c.b[d]=b;c.t[d]=s;add(c,be[d][r].wait[i]);}return r;}
// one micro step: results in out (a run of unknown length may go two ways); returns 0 halt, 1 ok, 2+d: side d must be uncovered
static Cf out[2];static int no;
static void put(Cf&c,int d,int b,int n){int e=d?endb(b,n):b;int t=c.t[d];
  if(t==0){if((d?e:b)==0){if(n>=LO){n=n==LO?LO+3:n-1;}else n--;if(!d)b=1;if(!n)return;}c.t[d]=S(b,n);return;}
  int touch=d?sb(t):endb(sb(t),sn(t)),mine=d?e:b;
  if(touch!=mine){int a=sn(t),m=a+n;if(a>=LO||n>=LO)m=LO+(m&3);else m=cl(m);c.t[d]=S(d?b:sb(t),m);return;}
  c.b[d]=delta(d,c.b[d],t);c.t[d]=S(b,n);}
static inline void used(Cf&c,int d){c.t[d]=c.b[d]?NO:0;}
static int micro(const Cf&c0){no=0;if(c0.t[0]==NO)return 2;if(c0.t[1]==NO)return 3;Cf c=c0;int l=c.t[0],r=c.t[1];
  // the summary of a blank side is state 0
  if(c.st==A&&r&&sb(r)!=c.h&&sn(r)>=4){int n=sn(r),k=n>=LO?LO:n&~3,m=n&3;if(m)c.t[1]=S(sb(r),m);else used(c,1);put(c,0,1-c.h,k);out[no++]=c;return 1;}
  if(((c.st==B&&!c.h)||(c.st==C&&c.h))&&l&&endb(sb(l),sn(l))==1-c.h&&sn(l)>=2){int n=sn(l),k=n>=LO?LO+(n&2):n&~1;if(n&1)c.t[0]=S(sb(l),1);else used(c,0);put(c,1,c.h,k);out[no++]=c;return 1;}
  const char*x=M+7*c.st+3*c.h;if(x[2]=='-')return 0;int w=x[0]-'0';c.st=x[2]-'A';int d=x[1]=='R'?1:0;put(c,1-d,w,1);
  int t=c.t[d];if(!t){c.h=0;out[no++]=c;return 1;}
  int b=sb(t),n=sn(t);c.h=d?b:endb(b,n);int nb=d?b^1:b;
  if(n==1){used(c,d);out[no++]=c;}
  else if(n==LO){c.t[d]=S(nb,LO+3);out[no++]=c;c.t[d]=S(nb,LO-1);out[no++]=c;}
  else{c.t[d]=S(nb,n-1);out[no++]=c;}
  return 1;}
static string word(int d,const Cf&c){string w=be[d][c.b[d]].w;if(c.t[d]&&c.t[d]!=NO)w+=(char)c.t[d];return w;}
static string sh(const string&w,bool rev){string o;for(size_t i=0;i<w.size();i++){int s=w[rev?w.size()-1-i:i];o+=to_string(sn(s))+" ";}return o;}
static const char*TF;
static void save(int d,const Test&t){FILE*f=fopen(TF,"a");fprintf(f,"%d %d %d %ld .",d,t.st,t.h,t.mv);for(char x:t.near)fprintf(f,"%c",x+48);fprintf(f,"%s .",t.near.empty()?".":"");for(char x:t.other)fprintf(f,"%c",x+48);fprintf(f,"\n");fclose(f);}
static long H(const Cf&c){return sim(word(0,c),c.st,c.h,word(1,c),HM);}
static bool refine(u32 at){vector<u32> p;for(u32 i=at;i!=~0u;i=par[i])p.push_back(i);reverse(p.begin(),p.end());
  // all micro steps between the stored entries
  vector<Cf> q;for(size_t i=0;i<p.size();i++){Cf c=up(wk[p[i]]);u64 goal=i+1<p.size()?wk[p[i+1]]:~0ull;q.push_back(c);
    for(int j=0;j<300;j++){int r=micro(c);if(r!=1)break;bool hit=false;for(int z=0;z<no;z++)if(pk(out[z])==goal)hit=true;if(hit)break;if(no!=1)break;c=out[0];q.push_back(c);}}
  size_t n=q.size();long hv=H(q[n-1]);if(hv<0){printf("  last entry does not halt itself (%s| %c%d | %s)\n",sh(word(0,q[n-1]),0).c_str(),'A'+q[n-1].st,q[n-1].h,sh(word(1,q[n-1]),1).c_str());return false;}
  size_t i=n-1;while(i>0){long h2=H(q[i-1]);if(h2<0)break;hv=h2;i--;}
  if(!i){puts("  the start halts?");return false;}
  Cf a=q[i-1],b=q[i];int d;string w,near;
  auto show=[&](const char*s,const Cf&c){printf("    %s %s%s %c%d %s%s\n",s,sh(word(0,c),0).c_str(),c.t[0]==NO?"_":"",'A'+c.st,c.h,c.t[1]==NO?"_":"",sh(word(1,c),1).c_str());};
  printf("  way %zu, %zu back:\n",n,n-i);show("not",a);show("halt",b);
  vector<string> ws;vector<int> ds;vector<string> ns;
  if(a.t[0]==NO||a.t[1]==NO){d=a.t[0]==NO?0:1;w=word(d,a);ds.push_back(d);ws.push_back(w);ns.push_back("");
    // rep of a on side d against rep(b')+run : same class of state a.b[d]
    Test t{b.st,b.h,"",word(1-d,b),0};string w2=word(d,b);long h1=d?sim(t.other,t.st,t.h,w2,HM):sim(w2,t.st,t.h,t.other,HM);long h0=d?sim(t.other,t.st,t.h,w,HM):sim(w,t.st,t.h,t.other,HM);
    if((h1>=0)==(h0>=0)){puts("    pop without difference");return false;}
    t.mv=h1*3+3000;TS[d].push_back(t);save(d,t);return true;}
  micro(a);
  for(d=0;d<2;d++)if(b.b[d]!=a.b[d]&&a.t[d]&&a.t[d]!=NO){string w1=word(d,a);string w2=be[d][b.b[d]].w;if(w1==w2)continue;string nr=b.t[d]&&b.t[d]!=NO?string(1,(char)b.t[d]):"";
    Test t{b.st,b.h,nr,word(1-d,b),0};auto f=[&](const string&w){string x=w+nr;return d?sim(t.other,t.st,t.h,x,HM):sim(x,t.st,t.h,t.other,HM);};long h1=f(w2),h0=f(w1);
    if((h1>=0)!=(h0>=0)){t.mv=max(h1,h0)*3+3000;TS[d].push_back(t);save(d,t);return true;}}
  puts("    no word was mixed up: a long run became short");return false;}
int main(int c,char**v){KK[0]=atoi(v[1]);KK[1]=atoi(v[2]);LO=atoi(v[3]);double sec=atof(v[4]);TF=v[5];int st0=c>6?v[6][0]-'A':A;setvbuf(stdout,0,_IOLBF,1<<12);
  if(FILE*f=fopen(TF,"r")){int d,s,h;long mv;char x[4000],y[4000];while(fscanf(f,"%d %d %d %ld .%3999s",&d,&s,&h,&mv,x)==5||0){/*near may be empty*/string a,b;
      a=x;if(fscanf(f," .%3999[^\n]",y)==1)b=y;else b="";
      if(a==".")a="";                     // written as ". ." when empty
      for(char&z:a)z-=48;for(char&z:b)z-=48;TS[d].push_back({s,h,a,b,mv});}fclose(f);printf("%zu+%zu tests read\n",TS[0].size(),TS[1].size());}
  double t0=clock();
  for(int it=0;;it++){for(int d=0;d<2;d++){be[d].clear();bid[d].clear();mk(d,"");}TB.clear();wk.clear();par.clear();Cf s{{0,0},{0,0},(uc)st0,0};add(s,~0u);u32 bad=~0u;double t1=clock();
    for(size_t i=0;i<wk.size()&&bad==~0u;i++){Cf x=up(wk[i]);
      for(int j=0;;j++){int r=micro(x);if(!r){bad=i;break;}
        if(r>1){int d=r-2;if(j){add(x,i);break;}auto&y=be[d][x.b[d]];y.wait.push_back(i);size_t n=y.in.size();for(size_t z=0;z<n;z++){auto u=be[d][x.b[d]].in[z];Cf e=x;e.b[d]=u.first;e.t[d]=u.second;add(e,i);}break;}
        if(no==1&&j<200){x=out[0];continue;}
        Cf o[2]={out[0],out[1]};int m=no;for(int z=0;z<m;z++)add(o[z],i);break;}
      if(i%4096==0&&((clock()-t0)/CLOCKS_PER_SEC>sec||wk.size()>330000000)){printf("stopped: %zu of %zu, states %zu %zu, tests %zu %zu\n",i,wk.size(),be[0].size(),be[1].size(),TS[0].size(),TS[1].size());return 1;}
      if(i%20000000==19999999)printf("  %zuM of %zuM, states %zu %zu\n",i/1000000,wk.size()/1000000,be[0].size(),be[1].size());}
    printf("%d: tests %zu %zu, states %zu %zu, %zu configurations, %.1f s: %s\n",it,TS[0].size(),TS[1].size(),be[0].size(),be[1].size(),wk.size(),(clock()-t1)/CLOCKS_PER_SEC,bad==~0u?"CLOSED, NO HALT":"halt");
    if(bad==~0u)return 0;if(!refine(bad))return 2;}
}
