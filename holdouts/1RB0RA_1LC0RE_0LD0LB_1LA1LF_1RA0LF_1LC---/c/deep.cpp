// Deep exact run of 1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC--- on run lengths.
//
// The tape is a list of maximal runs of alternating cells.  Whenever the head steps left onto a long run, everything to
// its left is one call: "enter that part from the right in state s, until the head steps right out of it".  A call is
// simulated once with every long run kept as a symbol (only its length mod 4 is used), and the answer is kept as a linear
// map on the run lengths, together with the lower bounds the lengths must obey for the answer to hold.  When the same
// pattern (state, lengths mod 4, short lengths exactly) comes back inside a call, one period is replayed on symbols and,
// if it only adds constants, it is jumped as often as the lower bounds allow.  Nothing is estimated.
//
//   g++ -O2 -o deep deep.cpp -lgmpxx -lgmp
//   ./deep run SECONDS [EVERY]          from blank tape
//   ./deep pts LIMIT                    every outer point up to step LIMIT: step, state, run lists
//   ./deep from MAXCALLS < file         goes on from lines printed by pts
//   ./deep list MAXCALLS < file         one start per line, "r0 r1 ...": trip start on that run list; prints halt step or alive
#include <gmpxx.h>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <string>
#include <vector>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <ctime>
#include <iostream>
#include <sstream>
#include <memory>
#include <cmath>
using namespace std;
typedef mpz_class Z;
typedef vector<pair<int,long>> Form;          // sum of coefficient * length of run number i; empty: a plain number
enum {A,B,C,D,E,F};
static const int T=12;                        // runs of at least T cells are symbols
struct Tr{int w,right,s;} TB[6][2];
static void parse(const char*m){for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*x=m+7*s+3*r;TB[s][r]={x[0]=='1',x[1]=='R',x[2]=='-'?-1:x[2]-'A'};}}
struct Run{int b;Z v;Form f;};
typedef vector<Run> Runs;
struct Halt{Z s=0;};                         // s: steps of the calls around it
struct Stop{const char*why;};
static Form addf(const Form&f,const Form&g){
  if(f.empty())return g; if(g.empty())return f;
  Form r;size_t i=0,j=0;
  while(i<f.size()||j<g.size()){
    if(j==g.size()||(i<f.size()&&f[i].first<g[j].first))r.push_back(f[i++]);
    else if(i==f.size()||g[j].first<f[i].first)r.push_back(g[j++]);
    else{long c=f[i].second+g[j].second;if(c)r.push_back({f[i].first,c});i++;j++;}
  }
  return r;}
static inline int odd(const Z&v){return mpz_odd_p(v.get_mpz_t())?1:0;}
static inline int m4(const Z&v){return mpz_fdiv_ui(v.get_mpz_t(),4);}
struct Cons{Form f;Z k;};                     // k + sum f >= 0
struct Frame{
  Runs L,R;bool top,dirty=false;Z sv=0;Form sf;map<Form,Z> cons;   // cons: present slack
  void need(const Z&v,const Form&f,int m){Z k=v-m;needk(k,f);}
  void needk(const Z&k,const Form&f){auto it=cons.find(f);if(it==cons.end())cons.emplace(f,k);else if(k<it->second)it->second=k;}
  void steps(const Z&v,const Form&f){sv+=v;if(!f.empty())sf=addf(sf,f);}
  void pushL(int b,Z v,Form f){
    if(!L.empty()){Run&t=L.back();if((t.b^(odd(t.v)^1))!=b){t.v+=v;t.f=addf(t.f,f);return;}}
    else if(b==0){v-=1;b=1;if(v==0){if(!f.empty())dirty=true;return;}if(!f.empty())need(v,f,1);}
    L.push_back({b,v,f});}
  void pushR(int b,Z v,Form f){
    int e=b^(odd(v)^1);
    if(!R.empty()){Run&t=R.back();if(t.b!=e){t.b=b;t.v+=v;t.f=addf(t.f,f);return;}}
    else if(top&&e==0){v-=1;if(v==0){if(!f.empty())dirty=true;return;}if(!f.empty())need(v,f,1);}
    R.push_back({b,v,f});}
  int popL(){
    if(L.empty())return 0;
    Run&t=L.back();int e=t.b^(odd(t.v)^1);
    if(t.v==1){if(!t.f.empty())dirty=true;L.pop_back();}
    else{if(!t.f.empty())need(t.v,t.f,2);t.v-=1;}
    return e;}
  int popR(){
    if(R.empty())return top?0:-1;
    Run&t=R.back();int b=t.b;
    if(t.v==1){if(!t.f.empty())dirty=true;R.pop_back();}
    else{if(!t.f.empty())need(t.v,t.f,2);t.v-=1;t.b^=1;}
    return b;}
};
struct Entry{int st;Runs out;Z sk;Form sf;vector<Cons> cons;};
static unordered_map<string,vector<shared_ptr<Entry>>> MEMO;
static size_t nent=0,msize=0;static const size_t MEMOMAX=1500000000;   // the memory is emptied at about this many bytes
static long nc=0,nh=0,nm=0,nj=0,np_=0,nd=0;
static unsigned long budget=~0ul;
static void (*hook)(Frame&,int)=nullptr;
static map<string,long> ctx;                  // surroundings of the close calls
static bool wantctx=false;
static void sig(string&s,const Runs&L){for(auto&r:L){s.push_back(r.b?'+':'-');if(r.v<T)s.push_back((char)('a'+r.v.get_ui()));else s.push_back((char)('0'+m4(r.v)));}s.push_back('|');}
static Form subst(const Form&f,const Runs&L){Form g;for(auto&p:f){Form h=L[p.first].f;for(auto&q:h)q.second*=p.second;g=addf(g,h);}return g;}
static Z val(const Form&f,const Runs&L){Z t=0;for(auto&p:f)t+=L[p.first].v*p.second;return t;}
static int walk(Frame&fr,int st,int h,bool&atcall);
static int runframe(Frame&fr,int st);
struct Res{int st;Runs L;Z sv;shared_ptr<Entry> e;};
static void call(const Runs&L,int st,Res&r){
  nc++;if(!--budget)throw Stop{"budget"};
  string key(1,(char)('A'+st));sig(key,L);
  auto it=MEMO.find(key);
  if(it!=MEMO.end())for(auto&e:it->second){
    bool ok=true;
    for(auto&c:e->cons){Z t=c.k+val(c.f,L);if(t<0){ok=false;break;}}
    if(!ok)continue;
    nh++;r.st=e->st;r.L=e->out;for(auto&q:r.L)if(!q.f.empty())q.v+=val(q.f,L);
    r.sv=e->sk+val(e->sf,L);r.e=e;return;}
  nm++;
  Frame fr;fr.top=false;fr.L=L;
  for(size_t i=0;i<L.size();i++){fr.L[i].f.clear();if(L[i].v>=T)fr.L[i].f.push_back({(int)i,1});}
  int s2;try{s2=runframe(fr,st);}catch(Halt&h){h.s+=fr.sv;throw;}
  r.st=s2;r.L=fr.L;r.sv=fr.sv;r.e=nullptr;
  if(fr.dirty){nd++;return;}
  auto e=make_shared<Entry>();e->st=s2;e->out=fr.L;for(auto&q:e->out)if(!q.f.empty())q.v-=val(q.f,L);
  e->sf=fr.sf;e->sk=fr.sv-val(fr.sf,L);
  for(auto&c:fr.cons)e->cons.push_back({c.first,c.second-val(c.first,L)});
  if(msize>MEMOMAX){MEMO.clear();nent=msize=0;}
  msize+=600+16*e->sf.size();for(auto&q:e->out)msize+=80+16*q.f.size();for(auto&x:e->cons)msize+=100+16*x.f.size();
  auto&v=MEMO[key];v.insert(v.begin(),e);nent++;if(v.size()>6){v.pop_back();nent--;}
  r.e=e;}
static int docall(Frame&fr,int st){           // call on all of fr.L
  Runs old;old.swap(fr.L);Res r;call(old,st,r);fr.L.swap(r.L);
  if(!r.e){fr.dirty=true;for(auto&q:fr.L)q.f.clear();fr.sv+=r.sv;return r.st;}
  for(auto&q:old)if(!q.f.empty()&&q.v<T)fr.dirty=true;
  for(auto&q:fr.L)if(!q.f.empty())q.f=subst(q.f,old);
  fr.steps(r.sv,subst(r.e->sf,old));
  for(auto&c:r.e->cons){Form g=subst(c.f,old);if(!g.empty())fr.needk(c.k+val(c.f,old),g);}
  return r.st;}
// moves of the head until it leaves the region on the right (h=-1) or is about to enter a long run on the left (atcall)
static int walk(Frame&fr,int st,int h,bool&atcall){
  atcall=false;
  while(h>=0){
    np_++;
    if(st==A&&!fr.R.empty()&&fr.R.back().b!=h){
      Run&r=fr.R.back();
      if(r.v>=4){int q=m4(r.v);Z k=r.v-q;Form f=r.f;if(!f.empty())fr.need(r.v,f,4);
        if(q){r.v=q;r.f.clear();}else fr.R.pop_back();
        fr.pushL(1-h,k,f);fr.steps(k,f);continue;}
      if(!r.f.empty())fr.dirty=true;}
    if(((st==B&&h==0)||(st==C&&h==1))&&!fr.L.empty()){
      Run&r=fr.L.back();
      if((r.b^(odd(r.v)^1))==1-h){
        if(r.v>=2){int q=odd(r.v);Z k=r.v-q;Form f=r.f;if(!f.empty())fr.need(r.v,f,2);
          if(q){r.v=1;r.f.clear();}else fr.L.pop_back();
          fr.pushR(h,k,f);fr.steps(k,f);continue;}
        if(!r.f.empty())fr.dirty=true;}}
    if(wantctx&&st==D&&h==1){                 // the head reads the cell on its left next: a 1 there halts
      Z k=fr.L.empty()?Z(0):fr.L.back().v;
      if(k<4){string s;for(int i=(int)fr.L.size()-3;i<(int)fr.L.size();i++){if(i<0){s+=". ";continue;}auto&q=fr.L[i];s+=(q.v<T?q.v.get_str():string("4n+")+(char)('0'+m4(q.v)))+" ";}
        s+="[1] ";for(int i=(int)fr.R.size()-1;i>=(int)fr.R.size()-3;i--){if(i<0){s+=". ";continue;}auto&q=fr.R[i];s+=(q.v<T?q.v.get_str():string("4n+")+(char)('0'+m4(q.v)))+" ";}
        ctx[s]++;}}
    Tr t=TB[st][h];if(t.s<0){fr.sv+=1;throw Halt();}
    fr.sv+=1;st=t.s;
    if(t.right){fr.pushL(t.w,1,Form());h=fr.popR();continue;}
    fr.pushR(t.w,1,Form());
    if(!fr.L.empty()&&fr.L.back().v>=T){atcall=true;return st;}
    h=fr.popL();}
  return st;}
static bool jump1(Frame&fr,int st,long n){
  Frame g;g.top=fr.top;g.L=fr.L;g.R=fr.R;int i=0;
  for(auto&q:g.L){q.f.clear();if(q.v>=T)q.f.push_back({i,1});i++;}
  for(auto&q:g.R){q.f.clear();if(q.v>=T)q.f.push_back({i,1});i++;}
  int s=st;
  for(long k=0;k<n;k++){s=docall(g,s);if(g.dirty)return false;int h=g.popR();if(h<0)return false;bool c;s=walk(g,s,h,c);if(!c||g.dirty)return false;}
  if(s!=st||g.L.size()!=fr.L.size()||g.R.size()!=fr.R.size())return false;
  vector<Z> d;int N=fr.L.size()+fr.R.size();
  for(i=0;i<N;i++){const Run&x=i<(int)fr.L.size()?fr.L[i]:fr.R[i-fr.L.size()],&y=i<(int)g.L.size()?g.L[i]:g.R[i-g.L.size()];
    if(x.b!=y.b)return false;Z e=y.v-x.v;
    if(x.v>=T){if(y.f.size()!=1||y.f[0]!=make_pair(i,1L)||m4(e))return false;}
    else if(!y.f.empty()||e!=0)return false;
    d.push_back(e);}
  Z m=-1;
  for(auto&c:g.cons){Z e=0;for(auto&p:c.first)e+=d[p.first]*p.second;if(e<0){Z q=c.second/(-e);if(m<0||q<m)m=q;}}
  if(m<0)throw Stop{"one period repeats for ever: never halts"};
  if(m<3)return false;
  Z dd=0;for(auto&p:g.sf)dd+=d[p.first]*p.second;
  fr.sv+=m*g.sv+dd*(m*(m-1)/2);fr.dirty=true;i=0;
  for(auto&q:fr.L){q.v+=m*d[i++];q.f.clear();}
  for(auto&q:fr.R){q.v+=m*d[i++];q.f.clear();}
  nj++;return true;}
static bool jump(Frame&fr,int st,long n){try{return jump1(fr,st,n);}catch(Halt&){return false;}}
static int loop(Frame&fr,int st){             // fr is about to enter fr.L in state st
  unordered_map<string,long> seen;long n=0;
  while(1){
    n++;if(fr.top&&hook)hook(fr,st);
    string key(1,(char)('A'+st));sig(key,fr.L);sig(key,fr.R);
    auto it=seen.find(key);
    if(it!=seen.end()&&jump(fr,st,n-it->second)){seen.clear();if(fr.top&&hook)hook(fr,st);}
    else seen[key]=n;
    st=docall(fr,st);int h=fr.popR();if(h<0)return st;
    bool c;st=walk(fr,st,h,c);if(!c)return st;}}
static int runframe(Frame&fr,int st){int h=fr.popL();bool c;st=walk(fr,st,h,c);if(!c)return st;return loop(fr,st);}

static double T0;static double now(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
static double lg(const Z&v){long e;double m=mpz_get_d_2exp(&e,v.get_mpz_t());return (log2(m)+e)*0.30102999566398120;}
static double LIM;static long EV=1000,CNT=0;static Z PL;static double nextp=0;
static void hrun(Frame&fr,int){CNT++;double t=now()-T0;
  if(t>=nextp){printf("%8.0fs steps 10^%.2f runs %zu outer %ld calls %ld hit %ld jumps %ld memo %zu close %zu\n",t,lg(fr.sv),fr.L.size()+fr.R.size(),CNT,nc,nh,nj,nent,ctx.size());fflush(stdout);nextp=t+EV;}
  if(t>LIM)throw Stop{"time"};}
static void hpts(Frame&fr,int st){if(fr.sv>PL)throw Stop{"limit"};
  cout<<fr.sv<<" "<<st;for(auto&q:fr.L)cout<<" "<<q.b<<":"<<q.v;cout<<" |";for(auto&q:fr.R)cout<<" "<<q.b<<":"<<q.v;cout<<"\n";}
int main(int c,char**v){
  parse("1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---");T0=now();
  string m=c>1?v[1]:"";
  if(m=="run"||m=="pts"){
    if(m=="run"){LIM=atof(v[2]);if(c>3)EV=atol(v[3]);hook=hrun;wantctx=true;}else{PL=Z(v[2]);hook=hpts;}
    Frame fr;fr.top=true;
    try{runframe(fr,A);}catch(Halt&h){cout<<"HALT "<<fr.sv+h.s<<endl;}
    catch(Stop&s){if(m=="run"){printf("stop: %s; steps 10^%.2f; runs:",s.why,lg(fr.sv));for(auto&q:fr.L)printf(" %.1f",lg(q.v));printf(" |");for(int i=fr.R.size();i--;)printf(" %.1f",lg(fr.R[i].v));puts("");
      for(auto&p:ctx)printf("%8ld  %s\n",p.second,p.first.c_str());}}
  }else if(m=="from"){                        // lines as printed by pts; runs on from there
    unsigned long mc=atol(v[2]);string line,w;
    while(getline(cin,line)){istringstream is(line);Frame fr;fr.top=true;int st;is>>w>>st;bool right=false;
      while(is>>w){if(w=="|"){right=true;continue;}Run r{w[0]-'0',Z(w.substr(2)),Form()};(right?fr.R:fr.L).push_back(r);}
      budget=mc;nc=0;
      try{loop(fr,st);}
      catch(Halt&h){cout<<"halt "<<fr.sv+h.s<<" "<<nc<<endl;}
      catch(Stop&s){cout<<"alive "<<fr.sv<<" "<<nc<<endl;}}
  }else if(m=="list"){
    unsigned long mc=atol(v[2]);string line;
    while(getline(cin,line)){istringstream is(line);Frame fr;fr.top=true;Z x;Runs r;int b=0;bool first=true;
      while(is>>x){if(first){x-=1;b=1;first=false;}if(x>0)r.push_back({b,x,Form()});b=b^(odd(x)^1);}
      // the head stands on the first cell (a 0) in state A
      for(int i=r.size();i--;)fr.pushR(r[i].b,r[i].v,Form());
      budget=mc;
      try{bool cc;int st=walk(fr,A,0,cc);loop(fr,st);}
      catch(Halt&h){cout<<"halt "<<fr.sv+h.s<<"\n";}
      catch(Stop&s){cout<<"alive "<<s.why<<"\n";}}
  }
}
