// The rounds of 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD, exactly and many head entries at once.
//
// py/left.py shows that the left end works by itself: one round enters the word on its right once in state D and seven
// times in state B, the next round (D B) four times and then B eight times, and each round adds 011011 in front of the word.
// Here the word is a chain of blocks of M cells.  A block turns the run-length list of head entries it gets into the list
// for the block behind it, guessing the answers.  The next block checks the guesses, and a wrong one is mended where it
// happened.  So every result is a real run of the machine: the guesses change the speed only.
//
//   g++ -O2 -std=c++17 -o rounds rounds.cpp -lgmpxx -lgmp -lpthread        (Ubuntu: apt-get install libgmp-dev)
//   ./rounds run STATEFILE SECONDS     from the word of step 3,154,988 (round 0) or from the state file, if there is one
//   ./rounds past                      the same input; prints log2 of the entries that go past the end of the word (-1: none), or HALT
//   ./rounds test                      stdin: lines "KIND CELLS", KIND 0 or 1; prints the cells after one round, or HALT
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <cstdint>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <chrono>
#include <pthread.h>
#include <gmpxx.h>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef mpz_class Z;
#ifndef M
#define M 18
#endif
#ifndef HL
#define HL 6
#endif
enum {A,B,C,D,E,F,d_,e_};            // entries: a state, or d_ = D again while the answer is E, e_ = C again while it is B
static const char*TM="1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD";
static int TW[6][2],TD[6][2],TQ[6][2];
static inline int send(int op){return op==d_?D:op==e_?C:op;}
static inline int again(int op){return op==d_?E:op==e_?B:-1;}
static const int DEF[8]={B,D,E,A,A,E,A,E};
struct Ev{u32 b;uint8_t k,s;};        // k: 0 unset, 1 leaves left, 2 leaves right, 3 halt, 4 loop
static Ev inside(u32 b,int x,int s){  // cell 0 is bit 0
  while(x>=0&&x<M){int c=b>>x&1;if(TQ[s][c]<0)return{b,3,(uint8_t)s};b=(b&~(1u<<x))|((u32)TW[s][c]<<x);x+=TD[s][c];s=TQ[s][c];}
  return{b,(uint8_t)(x<0?1:2),(uint8_t)s};}
static Ev settle(Ev v,int op){for(int i=0;i<40;i++){if(v.k!=1)return v;if(again(op)!=v.s)return v;v=inside(v.b,0,send(op));}v.k=4;return v;}
static Ev *TE,*TB;static uint8_t*TC,*TS;
static inline Ev enter(u32 b,int op){Ev&v=TE[(size_t)b*8+op];if(!v.k)v=settle(inside(b,0,send(op)),op);return v;}
static inline Ev back(u32 b,int r,int op){Ev&v=TB[((size_t)b*8+op)*8+r];if(!v.k)v=settle(inside(b,M-1,r),op);return v;}
static inline int choose(u32 b,int s,int op){int u=s==D?d_:s==C?e_:-1;if(u<0)return s;uint8_t&c=TC[((size_t)b*8+op)*2+(s==D)];
  if(!c){Ev v=back(b,again(u),op);c=(v.k==2&&v.b==b&&v.s==s)?u+1:s+1;}return c-1;}
static inline int same(u32 b,int r,int op){uint8_t&c=TS[((size_t)b*8+op)*8+r];if(!c){Ev v=back(b,r,op);for(int a=0;a<6;a++){Ev w=back(b,a,op);if(w.k==v.k&&w.b==v.b&&w.s==v.s)c|=1<<a;}}return c;}
typedef uint16_t It;                  // entry + 8 * set of allowed answers
typedef vector<It> W;
struct Seg{W w;Z n;};
typedef vector<Seg> Prog;
static void push(Prog&P,const It*w,size_t L,const Z&n){
  if(!L||n==0)return;Z k=n;
  for(size_t p=1;p<=L/2;p++)if(L%p==0&&equal(w+p,w+L,w)){k*=(unsigned long)(L/p);L=p;break;}
  if(!P.empty()&&P.back().w.size()==L&&equal(w,w+L,P.back().w.begin())){P.back().n+=k;return;}
  P.push_back({W(w,w+L),k});
  while(P.size()>=2){Seg&a=P[P.size()-1],&b=P[P.size()-2];
    if(a.w==b.w){b.n+=a.n;P.pop_back();continue;}
    if(b.n==1&&a.n==1&&a.w.size()+b.w.size()<=24){
      W c=b.w;c.insert(c.end(),a.w.begin(),a.w.end());size_t N=c.size(),q=0;
      for(size_t p=1;p<=N/2;p++)if(equal(c.end()-p,c.end(),c.end()-2*p)){q=p;break;}
      P.pop_back();P.pop_back();
      if(q){if(N>2*q)P.push_back({W(c.begin(),c.end()-2*q),1});P.push_back({W(c.end()-q,c.end()),2});continue;}
      P.push_back({c,1});continue;}
    if(b.n>1&&a.n==1&&a.w.size()>=b.w.size()&&equal(b.w.begin(),b.w.end(),a.w.begin())){
      W r(a.w.begin()+b.w.size(),a.w.end());b.n+=1;P.pop_back();if(!r.empty())P.push_back({r,1});continue;}
    break;}
}
struct Node{u32 b;u64 h;};            // cells and the last HL exchanges with the block behind
static vector<Node> T;
static inline u64 hist(u64 h,int o,int r){return ((h<<6)|(u64)(o*8+r))&((1ull<<(6*HL))-1);}
static unordered_map<u64,uint8_t> PRED;
static inline u64 key(u32 b,int s,int op,u64 h){return (((u64)b<<6|(u64)(s*8+op))<<(6*HL))|h;}
struct Cur{size_t s,i;Z j,ops;u32 b;Ev ev;u64 h;Z cnt;};  // place in the list, entries used and entries sent so far
typedef vector<pair<u64,uint8_t>> Used;
enum{OK,STOP,HALT,AT};
struct End{int t;Z q;int r;int op,o;};
static u64 nEx,nRe;static size_t maxbits;  // 2^maxbits visits were really made somewhere in this round
static End gen(const Prog&P0,Cur&c,Prog*P,const Z*limit,Used&used){
  Z&cnt=c.cnt;Z m,t;vector<It> buf;struct S{u32 b;u64 h;Z j,cnt;size_t pl;};vector<S> seen;
  while(c.s<P0.size()){
    const W&w=P0[c.s].w;const Z&n=P0[c.s].n;seen.clear();buf.clear();
    while(c.j<n){
      if(c.i==0&&c.ev.k==0){
        for(size_t x=0;x<seen.size();x++)if(seen[x].b==c.b&&seen[x].h==c.h){
          Z g=c.j-seen[x].j,du=cnt-seen[x].cnt;size_t pl=seen[x].pl;m=n-c.j;m/=g;
          if(limit&&du!=0){t=*limit-cnt;t/=du;if(t<m)m=t;}
          if(m>0){if(du!=0&&P)push(*P,&buf[pl],buf.size()-pl,m);
            cnt+=du*m;c.j+=g*m;c.ops+=g*m*(unsigned long)w.size();seen.clear();buf.clear();}
          break;}
        if(c.j>=n)break;
        bool f=false;for(auto&x:seen)if(x.b==c.b&&x.h==c.h){x.j=c.j;x.cnt=cnt;x.pl=buf.size();f=true;}
        if(!f)seen.push_back({c.b,c.h,c.j,cnt,buf.size()});
        }
      int op=w[c.i]&7,al=w[c.i]>>3;Ev v;
      if(!c.ev.k){v=enter(c.b,op);}else{v=c.ev;c.ev.k=0;}
      while(v.k==2){int o=choose(v.b,v.s,op);u64 k=key(v.b,v.s,op,c.h);int r=-1;
        for(auto&x:used)if(x.first==k){r=x.second;break;}
        if(r<0){auto it=PRED.find(k);r=it==PRED.end()?DEF[o]:it->second;used.push_back({k,(uint8_t)r});}
        if(limit&&cnt==*limit){c.b=v.b;c.ev=v;return{AT,0,0,op,o};}
        It x=o|same(v.b,r,op)<<3;buf.push_back(x);if(P)push(*P,&x,1,1);
        cnt+=1;c.h=hist(c.h,o,r);v=back(v.b,r,op);}
      if(v.k==3){c.b=v.b;return{HALT,0,0,0,0};}
      if(v.k!=1){puts("loop inside a block");exit(3);}
      c.b=v.b;c.ops+=1;if(++c.i==w.size()){c.i=0;c.j+=1;}
      if(!(al>>v.s&1))return{STOP,c.ops-1,v.s,0,0};}
    c.s++;c.j=0;c.i=0;}
  return{OK,0,0,0,0};}
// One level per block.  A level guesses the answers from behind, writes its list, and the next level checks the guesses.
// A wrong one is mended where it happened; levels far behind the front are dropped.
struct Mark{Cur c;Used used;};
struct Level{Prog out;vector<Mark> marks;Cur c;bool halt;};
static size_t KEEP=3000;
static vector<Level*> V;static Prog In0;
static const Prog&input(size_t i){return i?V[i-1]->out:In0;}
static void place(const Prog&P,Cur&c){Z r=c.ops,t;for(c.s=0;c.s<P.size();c.s++){t=P[c.s].n*(unsigned long)P[c.s].w.size();if(r<t){unsigned long L=P[c.s].w.size();c.j=r/L;t=r%L;c.i=t.get_ui();return;}r-=t;}c.j=0;c.i=0;}
static void cut(Prog&P,Z q){for(size_t k=0;k<P.size();k++){size_t L=P[k].w.size();Z t=P[k].n*(unsigned long)L;if(q>=t){q-=t;continue;}
  W w=P[k].w;Z n=q/(unsigned long)L;t=q%(unsigned long)L;P.resize(k);if(n>0)P.push_back({w,n});size_t r=t.get_ui();if(r)push(P,&w[0],r,1);return;}}
static bool mend(size_t i,const Z&q,int r);
// run level i to the end of its list; false: level 0 got an answer that is not allowed
static bool advance(size_t i){
  for(;;){Level&l=*V[i];if(l.halt)return true;const Prog&P=input(i);place(P,l.c);
    End e=gen(P,l.c,&l.out,nullptr,l.marks.back().used);
    if(e.t==OK)return true;if(e.t==HALT){l.halt=true;return true;}
    if(i==0)return false;
    if(!mend(i-1,e.q,e.r))return false;if(!advance(i-1))return false;}}
static bool mend(size_t i,const Z&q,int r){
  if(!V[i]){puts("a mend went back further than the levels kept: raise KEEP");exit(3);}
  nRe++;Level&l=*V[i];l.halt=false;while(l.marks.back().c.cnt>q)l.marks.pop_back();
  const Prog&P=input(i);Cur c=l.marks.back().c;place(P,c);End a=gen(P,c,nullptr,&q,l.marks.back().used);
  if(a.t!=AT){puts("replay lost its place");exit(3);}
  cut(l.out,q);PRED[key(c.ev.b,c.ev.s,a.op,c.h)]=r;It x=a.o|same(c.ev.b,r,a.op)<<3;push(l.out,&x,1,1);
  Ev v=back(c.ev.b,r,a.op);c.cnt=q+1;c.h=hist(c.h,a.o,r);
  if(v.k==3){c.b=v.b;l.c=c;l.halt=true;return true;}
  if(v.k!=1&&v.k!=2){puts("loop inside a block");exit(3);}
  c.ev=v;l.c=c;l.marks.push_back({c,{}});
  if(v.k==1){const W&w=P[c.s].w;int al=w[c.i]>>3;c.b=v.b;c.ev.k=0;Z k=c.ops;c.ops+=1;l.c=c;l.marks.back().c=c;
    if(!(al>>v.s&1)){if(i==0)return false;return mend(i-1,k,v.s);}}
  return true;}
static size_t last;static double past;  // the word's last block, and log2 of the entries that go on behind it
static End all(const Prog&P0){past=-1;
  In0=P0;V.clear();End e{OK,0,0,0,0};size_t i=0;
  for(;;i++){
    if(i>=T.size())T.push_back({0,0});
    nEx++;Cur c{0,0,0,0,T[i].b,{0,0,0},T[i].h,0};Level*l=new Level;l->c=c;l->halt=false;l->marks.push_back({c,{}});V.push_back(l);
    if(!advance(i)){e.t=STOP;break;}
    if(i>=KEEP&&V[i-KEEP]){Level&o=*V[i-KEEP];T[i-KEEP]={o.c.b,o.c.h};if(o.halt)e.t=HALT;for(auto&s:o.out)maxbits=max(maxbits,mpz_sizeinbase(s.n.get_mpz_t(),2)-1);delete V[i-KEEP];V[i-KEEP]=nullptr;}
    if(i+1==last&&!l->out.empty()){Z q=0;for(auto&g:l->out)q+=g.n*(unsigned long)g.w.size();long x;double m=mpz_get_d_2exp(&x,q.get_mpz_t());past=x+log2(m);}
    if(l->out.empty())break;}
  for(size_t k=0;k<V.size();k++)if(V[k]){Level&o=*V[k];T[k]={o.c.b,o.c.h};if(o.halt)e.t=HALT;for(auto&s:o.out)maxbits=max(maxbits,mpz_sizeinbase(s.n.get_mpz_t(),2)-1);delete V[k];}
  V.clear();return e;}
static string text(){string s;for(auto&n:T)for(int i=0;i<M;i++)s+=char('0'+(n.b>>i&1));while(!s.empty()&&s.back()=='0')s.pop_back();return s;}
static void load(const string&s){vector<Node> O;O.swap(T);for(size_t i=0;i<s.size();i+=M){u32 b=0;for(int k=0;k<M&&i+k<s.size();k++)b|=(u32)(s[i+k]-'0')<<k;T.push_back({b,0});}}
static char**argv_;
static string sum64(const string&s){u64 h=1469598103934665603ull;for(char c:s){h^=(uint8_t)c;h*=1099511628211ull;}char b[20];snprintf(b,sizeof b,"%016llx",(unsigned long long)h);return b;}
static Prog seq(int par){It x=D|(1<<A)<<3,y=B|(1<<D)<<3;Prog P;P.push_back({W{x,y},par?4:1});P.push_back({W{y},par?8:6});return P;}
static void*go(void*){
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*q=TM+7*i+3*b;if(*q=='-'){TQ[i][b]=-1;continue;}TW[i][b]=q[0]-'0';TD[i][b]=q[1]=='R'?1:-1;TQ[i][b]=q[2]-'A';}
  size_t n=(size_t)1<<M;TE=(Ev*)calloc(n*8,sizeof(Ev));TB=(Ev*)calloc(n*64,sizeof(Ev));TC=(uint8_t*)calloc(n*16,1);TS=(uint8_t*)calloc(n*64,1);
  bool tail=!strcmp(argv_[1],"past");
  if(tail||!strcmp(argv_[1],"test")){ // lines "par cells" -> one round of each
    char*l=nullptr;size_t z=0;while(getline(&l,&z,stdin)>0){int par=l[0]-'0';string s(l+2);while(!s.empty()&&s.back()=='\n')s.pop_back();load(s);last=T.size();End e=all(seq(par));if(tail&&e.t==OK)printf("%.2f\n",past);else puts(e.t==HALT?"HALT":e.t==STOP?"STOP":text().c_str());}
    return 0;}
  static char buf[1<<27];int r=0,par=1;string s;
  for(const char*c="GGGGGGGGGGGcGGabGGcGGGaabaGaaGGGccbaaGcc";*c;c++)s+=*c=='G'?"011011":*c=='a'?"0111":*c=='b'?"0000":"0110";
  FILE*f=fopen(argv_[2],"r");if(f){if(fscanf(f,"%d %d %134000000s",&r,&par,buf)!=3){puts("bad state file");exit(2);}fclose(f);s=buf;}
  double lim=atof(argv_[3]);auto t0=chrono::steady_clock::now();
  for(;;){double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(el>lim)break;
    u64 a=nEx,b=nRe;load(s);last=T.size();maxbits=0;End e=all(seq(par));double e2=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    if(e.t==HALT){printf("HALT in round %d after %.1f s, visits over 2^%zu\n",r+1,e2,maxbits);fflush(stdout);break;}
    if(e.t==STOP){printf("another answer at the left end in round %d\n",r+1);break;}
    s="011011"+text();r++;par^=1;
    printf("round %d  %.1f s  cells %zu  visits over 2^%zu  past the end 2^%.1f  blocks %llu  mended %llu  learnt %zu  %s\n",r,e2,s.size(),maxbits,past,(unsigned long long)(nEx-a),(unsigned long long)(nRe-b),PRED.size(),sum64(s).c_str());fflush(stdout);
    string tmp=string(argv_[2])+".tmp";f=fopen(tmp.c_str(),"w");fprintf(f,"%d %d %s\n",r,par,s.c_str());fclose(f);rename(tmp.c_str(),argv_[2]);}
  return 0;}
int main(int c,char**v){argv_=v;if(c<2||(!strcmp(v[1],"run")&&c<4)){puts("see the head of the file");return 1;}pthread_t t;pthread_attr_t a;pthread_attr_init(&a);pthread_attr_setstacksize(&a,(size_t)8<<30);if(pthread_create(&t,&a,go,0)){puts("no thread");return 1;}pthread_join(t,0);}
