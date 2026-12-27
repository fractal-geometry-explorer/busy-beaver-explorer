// births.cpp: births.py in C++ (same operations, same tapes), for long runs and for random lists.
//   g++ -O2 -std=c++17 -DBIG -o births births.cpp -lgmpxx -lgmp     (exact big integers)
//   g++ -O2 -std=c++17 -o births64 births.cpp                       (128-bit integers, for `random`)
// ./births run E0 START SECONDS [EVERY]      from blank tape; E0 = 1RB|1LC|1RD, START = A..E (births.py, CORE)
// ./births dump E0 START BIRTHS              the tape when that many births are done, for comparison with births.py
// ./births run E0 START SECONDS EVERY log     also the near misses (a cursor stopped less than 64 pairs before the end of a huge run)
// ./births64 hazard E0 SEED SECONDS BITS LOG2ROUNDS   small random lists run on: near misses by size of the round number
// ./births64 plant E0 SEED STARTS BITS       lists with the first stage of the known halt put in: how many halt
// ./births64 random E0 SEED SECONDS BIRTHS BITS   lists with a random front and a long tail | 1 | 1 ...: event counts
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <map>
#include <random>
#include <algorithm>
#include <chrono>
#include <iostream>
using namespace std;
#ifdef BIG
#include <gmpxx.h>
typedef mpz_class Int;
static string str(const Int&a){return a.get_str();}
static bool odd(const Int&a){return mpz_odd_p(a.get_mpz_t());}
static long lo(const Int&a){return a.get_si();}
static Int divi(const Int&a,const Int&b){Int q;mpz_fdiv_q(q.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return q;}
static Int half(const Int&a){Int q;mpz_fdiv_q_2exp(q.get_mpz_t(),a.get_mpz_t(),1);return q;}
#else
typedef __int128 Int;
static string str(Int a){if(a==0)return "0";bool g=a<0;if(g)a=-a;string s;while(a){s+=char('0'+(int)(a%10));a/=10;}if(g)s+='-';reverse(s.begin(),s.end());return s;}
static bool odd(Int a){return a&1;}
static long lo(Int a){return (long)a;}
static Int divi(Int a,Int b){Int q=a/b;if(a%b<0)q--;return q;}
static Int half(Int a){return a>>1;}
#endif
typedef uint64_t W;                     // a word of cells with a leading 1; SEP = 0
static const W SEP=0;
static string ws(W w){if(!w)return "|";string s;int k=63-__builtin_clzll(w);while(k--)s+=char('0'+((w>>k)&1));return s;}
static int wl(W w){return 63-__builtin_clzll(w);}
struct Need{}; struct Halt{}; struct Bad{const char*m;};
#define REQ(c) do{if(!(c))throw Bad{#c};}while(0)
struct El{W w;Int n;bool operator==(const El&o)const{return w==o.w&&n==o.n;}};
typedef vector<El> Els;
struct Blk{Els x;Int c;};
static int TW[5][2],TD[5][2],TS[5][2];
static void table(const string&e0){
  int t[5][2][3]={{{1,1,1},{0,-1,2}},{{1,1,2},{0,1,0}},{{1,-1,0},{0,-1,3}},{{1,-1,4},{0,1,1}},{{0,0,0},{1,-1,5}}};
  t[4][0][0]=1;t[4][0][1]=e0[1]=='R'?1:-1;t[4][0][2]=e0[2]-'A';
  for(int i=0;i<5;i++)for(int j=0;j<2;j++){TW[i][j]=t[i][j][0];TD[i][j]=t[i][j][1];TS[i][j]=t[i][j][2];}
}
struct It{int k;Int n;};                // k = 0, 1: a cell; 2: a run
struct Eng{
  vector<It> L,R;int st=0;bool whole=true;
  static void push(vector<It>&S,int b){
    if(b==0&&!S.empty()&&S.back().k==1){S.pop_back();if(!S.empty()&&S.back().k==2)S.back().n+=1;else S.push_back({2,1});}
    else S.push_back({b,0});}
  bool step(){                          // false: halt
    if(R.empty()&&!whole)throw Need();
    int cur=0;
    if(!R.empty()){
      if(R.back().k==2){
        if(st==0){It t=std::move(R.back());R.pop_back();if(!L.empty()&&L.back().k==2)L.back().n+=t.n;else L.push_back(std::move(t));return true;}
        if(R.back().n==1)R.pop_back();else R.back().n-=1;
        R.push_back({1,0});cur=0;
      }else{cur=R.back().k;R.pop_back();}
    }
    if(st==0&&cur==1&&!L.empty()&&L.back().k==2&&L.back().n>=3){
      Int n=L.back().n-2;L.back().n=1;R.push_back({0,0});R.push_back({2,n});R.push_back({1,0});R.push_back({1,0});return true;}
    if(st==5){if(cur==1)return false;st=0;return mv(0,-1);}
    int w=TW[st][cur],d=TD[st][cur];st=TS[st][cur];return mv(w,d);
  }
  bool mv(int w,int d){
    if(d==1){push(L,w);return true;}
    push(R,w);int c=0;
    if(!L.empty()){
      if(L.back().k==2){if(L.back().n==1)L.pop_back();else L.back().n-=1;L.push_back({1,0});c=0;}
      else{c=L.back().k;L.pop_back();}
    }
    push(R,c);return true;}
  bool at()const{return st==0&&L.empty()&&(R.empty()||R.back().k!=1);}
  bool event(){for(;;){if(!step())return false;if(at())return true;}}
};
static void parse(vector<It>&R,Int&m,Els&els){  // R is read from its end
  struct T{int k;Int n;W w;};static vector<T> o;o.clear();static vector<It*> q;static vector<char> c;q.clear();c.clear();
  for(size_t i=R.size();i--;){It&x=R[i];if(x.k==2){if(x.n>2){c.push_back(2);q.push_back(&x);}else{int n=(int)lo(x.n);while(n--){c.push_back(0);c.push_back(1);q.push_back(0);q.push_back(0);}}}
    else{c.push_back(x.k);q.push_back(0);}}
  W buf=1;size_t N=c.size(),i=0;
  auto fl=[&](){if(buf!=1){o.push_back({1,0,buf});buf=1;}};
  auto run=[&](const Int&n){if(!o.empty()&&o.back().k==0)o.back().n+=n;else o.push_back({0,n,0});};
  while(i<N){
    if(c[i]==2){fl();run(q[i]->n);i++;continue;}
    size_t j=i;while(j+1<N&&c[j]==0&&c[j+1]==1)j+=2;
    if(j>i){fl();run(Int((long)((j-i)/2)));i=j;}
    else if(i+4<N&&!c[i]&&!c[i+1]&&c[i+2]==1&&c[i+3]==1&&!c[i+4]){fl();o.push_back({1,0,SEP});i+=5;}
    else{REQ(buf<(1ull<<62));buf=buf*2+c[i];i++;}
  }
  while(buf>1&&!(buf&1))buf>>=1;
  if(buf!=1)o.push_back({1,0,buf});
  m=0;els.clear();i=0;if(!o.empty()&&o[0].k==0){m=std::move(o[0].n);i=1;}
  while(i<o.size()){El e{o[i].w,0};i++;if(i<o.size()&&o[i].k==0){e.n=std::move(o[i].n);i++;}els.push_back(std::move(e));}
}
static void cross(int&mode,const Int&n,Int&out,Int&cost){ // mode 0 = A, 1 = B
  bool d=odd(n);
  if(!mode){if(d){out=3*n;cost=n+1;mode=1;}else{out=3*n+4;cost=n+2;}}
  else{if(d){out=3*n+8;cost=n+3;mode=0;}else{out=3*n+4;cost=n+2;}}}
struct Stack{
  vector<Blk> b;bool left;
  void push(const Els&x,const Int&c){if(c<=0||x.empty())return;if(!b.empty()&&b.back().x==x)b.back().c+=c;else b.push_back({x,c});fix();}
  void push1(El&&e){if(!b.empty()&&b.back().x.size()==1&&b.back().x[0]==e)b.back().c+=1;else{Blk k;k.x.push_back(std::move(e));k.c=1;b.push_back(std::move(k));}fix();}
  static bool one(const Blk&k){return k.x.size()==1&&k.c==1;}
  void fix(){
    for(;;){
      bool again=false;size_t N=b.size();
      if(!N||!one(b[N-1])||N<2)return;
      for(size_t p=2;p<=4&&!again;p++){
        auto at=[&](size_t base,size_t i)->const El&{return b[left?base+i:base+p-1-i].x[0];};
        if(N>p&&b[N-p-1].x.size()==p){
          bool ok=true;for(size_t i=N-p;i<N&&ok;i++)ok=one(b[i]);
          for(size_t i=0;i<p&&ok;i++)ok=at(N-p,i)==b[N-p-1].x[i];
          if(ok){b.resize(N-p);b.back().c+=1;again=true;break;}}
        if(N>=2*p){
          bool ok=true;for(size_t i=N-2*p;i<N&&ok;i++)ok=one(b[i]);
          for(size_t i=0;i<p&&ok;i++)ok=b[N-2*p+i].x[0]==b[N-p+i].x[0];
          if(ok){Els t;
            // tape order of the first period
            if(left)for(size_t i=0;i<p;i++)t.push_back(b[N-2*p+i].x[0]);
            else for(size_t i=0;i<p;i++)t.push_back(b[N-1-i].x[0]);
            b.resize(N-2*p);b.push_back({t,2});again=true;break;}}
      }
      if(!again)return;
    }}
  El pop(){
    Blk k=std::move(b.back());b.pop_back();
    if(k.c>1)b.push_back({k.x,k.c-1});
    size_t p=k.x.size();if(p==1)return std::move(k.x[0]);
    if(left){for(size_t i=0;i+1<p;i++)b.push_back({Els{k.x[i]},1});return k.x[p-1];}
    for(size_t i=p-1;i>=1;i--)b.push_back({Els{k.x[i]},1});return k.x[0];}
  bool empty()const{return b.empty();}
  const El&peek()const{return left?b.back().x.back():b.back().x[0];}
};
static map<string,long> CNT;
static bool LOG=false;static int GAP=16;
static void item(vector<It>&o,int k,const Int&n){
  if(k==2){if(n==0)return;if(!o.empty()&&o.back().k==2)o.back().n+=n;else o.push_back({2,n});}
  else if(k==1&&!o.empty()&&o.back().k==0){o.pop_back();if(!o.empty()&&o.back().k==2)o.back().n+=1;else o.push_back({2,1});}
  else o.push_back({k,0});}
static long EV=0,ST=0;                 // births whose old cursor stands in a run of 2^30 or more; those with a rest below 64
#ifdef BIG
static int ilog(const Int&x){return mpz_sizeinbase(x.get_mpz_t(),2);}
#else
static int ilog(Int x){int k=0;while(x>0){x>>=1;k++;}return k;}
#endif
struct Sim{
  Int m=0,rounds=0;long births=0,ops=0,nbw=0,n1111=0;Stack L,R;vector<Els> odd_ctx;
  Sim(){L.left=true;R.left=false;}
  void start(int st){Eng e;e.st=st;if(!e.event())throw Halt();Els x;parse(e.R,m,x);rounds=1;setR(x);}
  void setR(Els&x){for(size_t i=x.size();i--;)R.push1(std::move(x[i]));toL();}
  void toL(){
    while(!R.b.empty()){
      Blk&k=R.b.back();bool all=true;for(auto&e:k.x)if(e.w!=SEP||e.n<2){all=false;break;}
      if(all){Blk t=std::move(k);R.b.pop_back();if(t.x.size()==1&&t.c==1)L.push1(std::move(t.x[0]));else L.push(t.x,t.c);continue;}
      if(k.x[0].w==SEP&&k.x[0].n>=2){L.push1(R.pop());continue;}
      break;}}
  bool window(size_t k,Els&out){out.clear();while(!R.empty()&&(out.size()<k||out.back().n<1))out.push_back(R.pop());return R.empty();}
  void run(const Int&m0,const Els&els,bool whole,Int&m2,Els&e2){
    static vector<It> o;o.clear();item(o,2,m0);
    for(auto&e:els){if(e.w==SEP){item(o,0,0);item(o,2,1);item(o,1,0);item(o,0,0);}else for(int k=wl(e.w);k--;)item(o,(e.w>>k)&1,0);item(o,2,e.n);}
    while(!o.empty()&&o.back().k==0)o.pop_back();
    Eng e;e.whole=whole;e.R.reserve(o.size()+16);for(size_t i=o.size();i--;)e.R.push_back(std::move(o[i]));
    if(!e.event())throw Halt();
    note(m0,els);parse(e.R,m2,e2);}
  void note(const Int&m0,const Els&els){
    for(size_t i=0;i<els.size();i++){const El&e=els[i];if(e.w==SEP)continue;
      if(e.n==0&&i+1<els.size()&&els[i+1].w==SEP){string s=ws(e.w);CNT[s]++;
        if(s!="0"&&s!="1"&&s!="10"&&s!="00"&&s!="11"){Els c;for(size_t j=i>3?i-3:0;j<els.size()&&j<i+4;j++)c.push_back(els[j]);odd_ctx.push_back(c);}}
      if(wl(e.w)>=3&&((e.w>>(wl(e.w)-3))&7)==7&&(i==0?m0>0:els[i-1].n>0))n1111++;}}
  static bool joins(const Els&a,const Els&b){size_t p=a.size(),q=b.size();return q>1&&p>1&&a[p-1]==b[q-1]&&b[q-1].n>=1&&a[p-2]==b[q-2];}
  typedef vector<Blk> Bs;
  static void singles(Els&e,Bs&o){o.clear();for(auto&x:e){Blk k;k.x.push_back(std::move(x));k.c=1;o.push_back(std::move(k));}}
  static Els cat(const Els&a,const Els&b){Els r=a;r.insert(r.end(),b.begin(),b.end());return r;}
  bool small_window(const Els&pre,Int&m2,Bs&out){
    vector<Blk> sv(R.b.end()-min<size_t>(R.b.size(),40),R.b.end());size_t svn=R.b.size();size_t keep=svn-sv.size();
    Els els,more,e2;bool wh=window(6,els);
    for(;;){
      try{run(m,cat(pre,els),wh,m2,e2);if(wh||joins(e2,els)){singles(e2,out);return true;}}catch(Need&){}
      REQ(!wh);
      if(els.size()>24){REQ(R.b.size()>=keep);R.b.resize(keep);R.b.insert(R.b.end(),sv.begin(),sv.end());return false;}
      wh=window(max<size_t>(4,els.size()),more);els.insert(els.end(),more.begin(),more.end());
    }}
  static bool insertion(const Els&a2,const Els&a1,size_t&s,Els&blk){
    if(a2.size()<=a1.size())return false;size_t lv=a2.size()-a1.size(),n=a1.size(),l=0,r=0;if(lv>400)return false;
    while(l<n&&a2[l]==a1[l])l++;while(r<n&&a2[a2.size()-1-r]==a1[n-1-r])r++;
    s=n-r;if(s>l)return false;blk.assign(a2.begin()+s,a2.begin()+s+lv);return true;}
  void block_window(const Els&pre,Int&m0,Bs&out){
    nbw++;const int CAP=5;size_t nb=4;
    for(;;){
      nb=min(nb,R.b.size());bool wh=nb==R.b.size();
      vector<const Blk*> bl;for(size_t i=0;i<nb;i++)bl.push_back(&R.b[R.b.size()-1-i]);
      auto go=[&](const vector<int>&caps,Int&mm,Els&ee){Els els;for(size_t i=0;i<nb;i++)for(int k=0;k<caps[i];k++)els.insert(els.end(),bl[i]->x.begin(),bl[i]->x.end());
        run(m,cat(pre,els),wh,mm,ee);if(!wh&&!joins(ee,els))throw Need();};
      vector<int> base;for(auto k:bl)base.push_back(k->c<CAP?(int)lo(k->c):CAP);
      struct In{size_t at;Els w;Int c;};vector<In> ins;Els e0;
      try{
        go(base,m0,e0);
        for(size_t i=0;i<nb;i++){if(bl[i]->c<=CAP)continue;
          vector<int> c1=base,c2=base;c1[i]++;c2[i]+=2;Int m1,mm;Els e1,ee;go(c1,m1,e1);go(c2,mm,ee);REQ(m1==m0&&mm==m0);
          size_t s1,s2;Els b1,b2;REQ(insertion(e1,e0,s1,b1)&&insertion(ee,e1,s2,b2)&&b1==b2&&s1==s2&&b1.size()==bl[i]->x.size());
          ins.push_back({s1,b1,bl[i]->c-CAP});}
      }catch(Need&){REQ(!wh);nb*=2;continue;}
      R.b.resize(R.b.size()-nb);out.clear();size_t at=0;
      stable_sort(ins.begin(),ins.end(),[](const In&a,const In&b){return a.at<b.at;});
      auto one=[&](size_t a,size_t b){for(;a<b;a++)out.push_back({Els{e0[a]},1});};
      for(auto&q:ins){one(at,q.at);out.push_back({q.w,q.c});at=q.at;}
      one(at,e0.size());return;
    }}
  void popfront(Els&fr){      // first 2 elements of the chain
    size_t q=2;fr.clear();auto&b=L.b;
    while(q&&!b.empty()){Blk k=b[0];
      if(k.x.size()<=q){fr.insert(fr.end(),k.x.begin(),k.x.end());q-=k.x.size();if(k.c>1)b[0].c-=1;else b.erase(b.begin());}
      else{fr.insert(fr.end(),k.x.begin(),k.x.begin()+q);vector<Blk> t;for(size_t i=q;i<k.x.size();i++)t.push_back({Els{k.x[i]},1});if(k.c>1)t.push_back({k.x,k.c-1});
        b.erase(b.begin());b.insert(b.begin(),make_move_iterator(t.begin()),make_move_iterator(t.end()));q=0;}}}
  void expl(){
    ops++;rounds+=1;bool birth=m==0;if(birth)births++;
    if(birth&&!L.empty()&&!R.empty()&&R.peek().w!=SEP){const Int&r=R.peek().n,&a=L.peek().n;   // old run a/3+r, r pairs left
      if(a/3+r>=((Int)1)<<30){ST++;if(r<64){EV++;if(LOG)printf("NEAR birth %ld log2(round) %d: %s pairs left\n",births,ilog(rounds),str(r).c_str());}}}
    if(birth&&LOG){int x=ilog(L.b.empty()?R.peek().n:L.b[0].x[0].n);if(ilog(rounds)-x>GAP){GAP=ilog(rounds)-x;printf("FRONT birth %ld log2(round) %d log2(run eaten) %d\n",births,ilog(rounds),x);}}

    Els pre;vector<Blk> mid;bool hm=false;El last;bool hl=!L.empty();if(hl)last=L.pop();
    if(birth&&hl){popfront(pre);if(pre.size()==2){mid.swap(L.b);hm=!mid.empty();}L.b.clear();}
    Els head=pre;if(hl)pre.push_back(std::move(last));
    Int m2;Bs e2;if(!small_window(pre,m2,e2))block_window(pre,m2,e2);
    if(!birth&&!L.empty())REQ(m2==m-1&&e2[0].x[0].w==SEP);
    m=m2;
    if(hm){
      REQ(e2.size()>=2&&e2[0].x.size()==1&&e2[1].x.size()==1&&e2[0].c==1&&e2[1].c==1&&e2[1].x[0]==head[1]&&e2[0].x[0].w!=SEP);
      for(size_t i=e2.size();i-->2;)pR(e2[i]);
      for(size_t i=mid.size();i--;)pR(mid[i]);
      pR(e2[1]);pR(e2[0]);
    }else for(size_t i=e2.size();i--;)pR(e2[i]);
    toL();}
  void pR(Blk&k){if(k.x.size()==1&&k.c==1)R.push1(std::move(k.x[0]));else R.push(k.x,k.c);}
  bool pure()const{return R.b.empty()||(R.b.size()==1&&R.b[0].x.size()==1&&R.b[0].x[0].w==SEP&&R.b[0].x[0].n==1);}
  static bool ones(W w){return w==3||w==14;}  // "1", "110"
  bool fast(){
    auto&b=R.b;size_t N=b.size();if(N<2||m<6)return false;
    if(b[N-1].x.size()!=1||b[N-1].c!=1||b[N-1].x[0].w!=SEP||b[N-1].x[0].n!=1)return false;
    Blk&k=b[N-2];if(k.x.size()!=1||k.c!=1||!ones(k.x[0].w))return false;
    int mode=k.x[0].w==3?0:1;Int n=k.x[0].n+(mode==0?1:0);if(n<1)return false;
    Blk s1=std::move(b[N-1]),s2=std::move(b[N-2]);b.pop_back();b.pop_back();bool done=false;Int o,r;
    while(!b.empty()){
      Blk&t=b.back();if(!(t.x[0].w==SEP&&t.x[0].n>=1))break;
      if(t.c>=2&&n==t.x.back().n){
        bool all=true;for(auto&e:t.x)if(e.w!=SEP||e.n<1){all=false;break;}
        if(all){int md=mode;Els outs;Int cost=0;int reps=1;size_t p=t.x.size();
          for(int rep=0;rep<2;rep++){for(size_t i=0;i<p;i++){cross(md,i?t.x[i-1].n:t.x[p-1].n,o,r);outs.push_back({SEP,o});cost+=r;}if(md==mode)break;reps=2;}
          W nx=b.size()>1?b[b.size()-2].x[0].w:SEP;Int c=t.c;if(nx!=SEP&&t.x.back().n<=1)c-=1;
          Int q=min(divi(c,Int(reps)),divi(Int(m-4),cost));
          if(q>=1&&md==mode){rounds+=q*cost;m-=q*cost;Int left=t.c-q*reps;Els tx=t.x;b.pop_back();L.push(outs,q);ops++;if(left>0)b.push_back({tx,left});done=true;continue;}}}
      int md=mode;cross(md,n,o,r);if(r>m-4)break;
      El e=R.pop();
      if(e.n<=1&&!R.empty()&&R.peek().w!=SEP){b.push_back({Els{e},1});break;}
      rounds+=r;m-=r;L.push1({SEP,o});ops++;mode=md;n=e.n;done=true;}
    if(!done){
      // undo a pop that split a block: the pieces are the same tape
      b.push_back(std::move(s2));b.push_back(std::move(s1));return false;}
    W w=mode==0?3:14;Int r2=mode==0?Int(n-1):n;
    if(r2==0&&!R.empty()&&R.peek().w!=SEP){El e=R.pop();int l=wl(e.w);w=(w<<l)|(e.w&((1ull<<l)-1));r2=e.n;}
    b.push_back({Els{El{w,r2}},1});b.push_back({Els{El{SEP,1}},1});return true;}
  bool walk(){
    auto&b=R.b;if(b.empty())return false;Blk&k=b.back();if(k.c!=1||k.x.size()!=1||k.x[0].w!=3)return false;
    Int j=half(k.x[0].n-6);
    if(!L.empty()){Int j2=half(m-6);if(j2<j)j=j2;if(j<1)return false;El e=L.pop();rounds+=2*j;e.n+=6*j;L.push1(std::move(e));m-=2*j;}
    else{if(j<1||m<1)return false;rounds+=2*j;m+=4*j;}
    b.back().x[0].n-=2*j;ops++;return true;}
  void step(){
    if(pure()&&m>8&&!R.empty()&&R.b[0].c>12){expl();Int j=m-3;rounds+=j;m-=j;R.b[0].c+=j;ops++;return;}
    if(fast()||walk())return;
    expl();}
  string show(){string s=str(m);auto el=[](const El&e){return " "+(e.w==SEP?string("|"):"\""+ws(e.w)+"\"")+" "+str(e.n);};
    for(auto&k:L.b){s+=" (";for(auto&e:k.x)s+=el(e);s+=")"+str(k.c);}s+=" ^";
    for(size_t i=R.b.size();i--;){s+=" (";for(auto&e:R.b[i].x)s+=el(e);s+=")"+str(R.b[i].c);}return s;}
};
static string ctx(const Els&c){string s;for(auto&e:c)s+=(e.w==SEP?string("|"):"\""+ws(e.w)+"\"")+" "+(e.n<60?str(e.n):string(odd(e.n)?"odd":"even"))+" ";return s;}
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
static void counts(){for(auto&k:CNT)printf(" %s:%ld",k.first.c_str(),k.second);printf("\n");fflush(stdout);}
int main(int c,char**v){
  string cmd=v[1];table(v[2]);
  if(cmd=="dump"){Sim s;s.start(v[3][0]-'A');long n=atol(v[4]);while(s.births<n)s.step();printf("%s\n%s\n",str(s.rounds).c_str(),s.show().c_str());return 0;}
  if(cmd=="run"){
    LOG=c>6;
    Sim s;double t0=now(),T=atof(v[4]);long ev=c>5?atol(v[5]):5000,nx=ev;
    auto line=[&](){printf("%s %s births %ld rounds 10^%zu ops %ld windows %ld blocks %zu 1111 %ld t %.0f |",v[2],v[3],s.births,str(s.rounds).size()-1,s.ops,s.nbw,s.L.b.size()+s.R.b.size(),s.n1111,now()-t0);counts();};
    size_t seen=0;
    try{s.start(v[3][0]-'A');while(1){s.step();if(s.births>=nx){nx+=ev;line();}
      if(s.odd_ctx.size()>seen){seen=s.odd_ctx.size();printf("RARE birth %ld: %s\n",s.births,ctx(s.odd_ctx.back()).c_str());fflush(stdout);}
      if((s.ops&255)==0&&now()-t0>T)break;}line();printf("no halt\n");}
    catch(Halt&){line();printf("HALT birth %ld in round %s\n",s.births,str(s.rounds).c_str());}
    catch(Bad&b){line();printf("FAILED %s\n",b.m);}
    return 0;}
  if(cmd=="plant"){    // 4 "1" x | .. | 1 "110" | y | .. | 1 | 1 .., numbers 2^BITS..2^(BITS+1): how often is that a halt
    mt19937_64 g(atol(v[3]));long N=atol(v[4]);int BITS=atoi(v[5]);long halts=0,bad=0,w1110=0,births=0;
    auto big=[&]()->Int{return (Int)(long)((1l<<BITS)+(long)(g()>>(64-BITS)));};
    Int lim=1;for(int i=0;i<BITS+9;i++)lim*=2;
    for(long z=0;z<N;z++){Sim s;s.m=4;s.R.b.push_back({Els{El{SEP,1}},big()});int k=2+g()%3;for(int i=0;i<k;i++)s.R.b.push_back({Els{El{SEP,big()}},1});
      s.R.b.push_back({Els{El{14,0}},1});s.R.b.push_back({Els{El{SEP,1}},1});k=g()%3;for(int i=0;i<k;i++)s.R.b.push_back({Els{El{SEP,big()}},1});s.R.b.push_back({Els{El{3,big()}},1});s.toL();string d=s.show();bool w=false;
      try{size_t seen=0;while(s.rounds<lim){s.step();for(;seen<s.odd_ctx.size();seen++){auto&c=s.odd_ctx[seen];for(size_t i=0;i+1<c.size();i++)if(c[i].n==0&&c[i+1].w==SEP&&c[i].w==30)w=true;}}}
      catch(Halt&){halts++;if(halts<3)printf("HALT round %s from %s\n",str(s.rounds).c_str(),d.c_str());}
      catch(Bad&b){bad++;}
      w1110+=w;births+=s.births;}
    printf("%s bits %d starts %ld w1110 %ld halts %ld bad %ld births %ld\n",v[2],BITS,N,w1110,halts,bad,births);return 0;}
  if(cmd=="hazard"){   // small random lists run on to round 2^LOG2ROUNDS: births, near misses and rare words by log2(round)
    mt19937_64 g(atol(v[3]));double t0=now(),T=atof(v[4]);int BITS=atoi(v[5]),LR=atoi(v[6]);
    vector<long> evb(64,0),stb(64,0),nb(64,0),n110(64,0),n1110(64,0),oth(64,0),hl(64,0),f1111(64,0);long st=0,bad=0;map<string,long> bads;
    auto big=[&]()->Int{int b=g()%(BITS+1);return (Int)(long)(1+(b?(g()>>(64-b)):0));};
    auto bin=[&](const Int&x){return min(63,ilog(x)*50/LR);};
    while(now()-t0<T)for(int z=0;z<20;z++){
      Sim s;s.m=big();s.R.b.push_back({Els{El{SEP,1}},big()});int k=g()%5;
      for(int i=0;i<k;i++){s.R.b.push_back({Els{El{SEP,big()}},1});}s.toL();st++;
      long pb=0,p1=0,e0=EV,s0=ST;size_t seen=0;int B=0;Int lim=1;for(int i=0;i<LR;i++)lim*=2;
      auto upd=[&](){B=bin(s.rounds);evb[B]+=EV-e0;stb[B]+=ST-s0;e0=EV;s0=ST;nb[B]+=s.births-pb;pb=s.births;f1111[B]+=s.n1111-p1;p1=s.n1111;
        for(;seen<s.odd_ctx.size();seen++){auto&c=s.odd_ctx[seen];if(s.rounds>(((Int)1)<<30)){printf("RARE log2(round) %d birth %ld: %s\n",ilog(s.rounds),s.births,ctx(c).c_str());fflush(stdout);}bool a=false,b=false;for(size_t i=0;i+1<c.size();i++)if(c[i].n==0&&c[i+1].w==SEP){if(c[i].w==14)a=true;if(c[i].w!=SEP&&c[i].w!=14&&wl(c[i].w)>=4&&(c[i].w&15)==14)b=true;}if(b)n1110[B]++;else if(a)n110[B]++;else oth[B]++;}};
      try{while(s.rounds<lim){s.step();upd();}}
      catch(Halt&){upd();hl[B]++;}
      catch(Bad&b){bad++;bads[b.m]++;}
    }
    printf("%s seed %s starts %ld bad %ld\n",v[2],v[3],st,bad);for(auto&b:bads)printf("  bad %ld %s\n",b.second,b.first.c_str());
    for(int i=0;i<64;i++)if(nb[i]+n110[i]+hl[i])printf("log2(round) %d: stalls %ld near %ld births %ld w110 %ld w1110 %ld other %ld f1111 %ld halts %ld\n",i*LR/50,stb[i],evb[i],nb[i],n110[i],n1110[i],oth[i],f1111[i],hl[i]);
    return 0;}
  if(cmd=="random"){
    mt19937_64 g(atol(v[3]));double t0=now(),T=atof(v[4]);long NB=atol(v[5]);int BITS=atoi(v[6]);long tot=0,st=0,bad=0,halts=0;map<string,long> rare;map<string,long> bads;
    auto big=[&]()->Int{int b=BITS/2+g()%(BITS/2+1);Int x=(Int)(unsigned long)(b>=64?g():(g()>>(64-b)));return x+(BITS<40?2:9);};
    while(now()-t0<T){for(int z=0;z<50;z++){
      Sim s;s.m=big();s.R.b.push_back({Els{El{SEP,1}},(Int)(unsigned long)(g()>>8)});int k=2+g()%6;vector<Int> f;for(int i=0;i<k;i++)f.push_back(big());
      string d=str(s.m);for(auto&x:f)d+=" | "+str(x);d+=" | 1^"+str(s.R.b[0].c);
      for(int i=k;i--;)s.R.b.push_back({Els{El{SEP,f[i]}},1});s.toL();st++;
      try{while(s.births<NB)s.step();}
      catch(Halt&){halts++;printf("HALT birth %ld round %s from %s\n",s.births,str(s.rounds).c_str(),d.c_str());fflush(stdout);}
      catch(Bad&b){bad++;bads[b.m]++;}
      for(auto&x:s.odd_ctx)if(rare[ctx(x)]++==0&&rare.size()<40){printf("RARE birth %ld %s FROM %s\n",s.births,ctx(x).c_str(),d.c_str());}
      tot+=s.births;}}
    printf("%s seed %s starts %ld births %ld bad %ld halts %ld |",v[2],v[3],st,tot,bad,halts);counts();for(auto&b:bads)printf("  bad %ld %s\n",b.second,b.first.c_str());
    for(auto&r:rare)printf("  rare %ld %s\n",r.second,r.first.c_str());
  }
}
