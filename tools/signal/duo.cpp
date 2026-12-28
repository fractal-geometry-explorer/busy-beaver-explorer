// duo: the two sides of a cut in conversation, each followed alone for 2^300 and more exchanges.
//
//   g++ -O2 -o duo tools/signal/duo.cpp && ulimit -s unlimited
//   HK=2 ./duo MACHINE ROUNDS PLAIN SECONDS PERIOD < start
//
// `start` has three lines: the cells left of the cut (nearest first), the cells right of it (nearest first), the state in which the head
// enters the right side.  A round is: PLAIN steps of the machine; the cuts at which the states of the crossings have become periodic (at most
// PERIOD pairs); for the best of them, both sides followed alone until one breaks the period.  The round ends there, and st.N has the three
// lines for the next one.  The line "data STEPS N PAIRS" is what tools/lean/TM/Talk.lean needs to prove the round: so many plain steps
// up to an entry into the right side, then N exchanges of the periodic word PAIRS (state in, state back).
// SECONDS bounds the time of one trial.  The program stops with HALT if the machine halts in a plain run.
// ROUNDS = 0: reads only a wall (the right side) and follows three sweeps of `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` as long as one
// of them repeats; the wall at the end is written to r0.out.
//
// Method (the proofs are in tools/lean/TM/Talk.lean): a side is a chain of short stretches.  A stretch guesses how the part behind it answers
// from the state of entry and the last HK exchanges with it, and is then worked out alone.  Words are trees with shared parts, cut at places
// that depend on the content only (TM/SharedWord.lean, class Store), so equal parts are the same node wherever they stand.
// Other settings (environment): SHORT, the least length of a stretch; BAD, the wrong guesses after which two stretches are joined;
// CUT, only this cut; CANDS, V, VV, more output.
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef unsigned __int128 u128; typedef u64 U;

struct Z{ // numbers below 2^512
  u64 w[8]; Z(u64 x=0){memset(w,0,sizeof w);w[0]=x;}
  bool small()const{return !(w[1]|w[2]|w[3]|w[4]|w[5]|w[6]|w[7]);}
  bool operator==(const Z&o)const{return !memcmp(w,o.w,sizeof w);} bool operator!=(const Z&o)const{return !(*this==o);}
  bool operator<(const Z&o)const{for(int i=7;i>=0;i--)if(w[i]!=o.w[i])return w[i]<o.w[i];return false;}
  Z&operator+=(const Z&o){u64 c=0;for(int i=0;i<8;i++){u128 t=(u128)w[i]+o.w[i]+c;w[i]=(u64)t;c=t>>64;}if(c){puts("overflow");exit(3);}return *this;}
  Z operator+(const Z&o)const{Z r=*this;r+=o;return r;}
  Z operator-(const Z&o)const{Z r;u64 b=0;for(int i=0;i<8;i++){u128 t=(u128)w[i]-o.w[i]-b;r.w[i]=(u64)t;b=(t>>64)?1:0;}return r;}
  Z operator*(const Z&o)const{Z r;for(int i=0;i<8;i++)if(w[i]){u64 c=0;for(int j=0;i+j<8;j++){u128 t=(u128)w[i]*o.w[j]+r.w[i+j]+c;r.w[i+j]=(u64)t;c=t>>64;}}return r;}
  u64 div(u64 p){u128 r=0;for(int i=7;i>=0;i--){r=(r<<64)|w[i];w[i]=(u64)(r/p);r%=p;}return r;} // quotient stays, remainder returned
  bool odd()const{return w[0]&1;} bool zero()const{return small()&&!w[0];}
  string dec()const{Z b=*this;string s;while(!b.zero())s+=char('0'+b.div(10));if(s.empty())s="0";reverse(s.begin(),s.end());return s;}
  double lg()const{if(zero())return -1;double x=0;int i=7;while(!w[i])i--;x=w[i];if(i)x+=w[i-1]/18446744073709551616.0;return log2(x)+64.0*i;}
};
struct ZH{size_t operator()(const Z&z)const{u64 h=0;for(int i=0;i<8;i++)h=h*0x9E3779B97F4A7C15ULL^z.w[i];return h^(h>>31);}};
static u64 mix(u64 x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);}
struct Key{u64 a,b;bool operator==(const Key&o)const{return a==o.a&&b==o.b;}};
struct KH{size_t operator()(const Key&k)const{return mix(k.a*0x9E3779B97F4A7C15ULL+mix(k.b));}};
enum{LEAF,PAIR,RUN};
struct Node{int t;u32 x;u64 y;Z n;};          // LEAF: symbol x; PAIR: x, y; RUN: x repeated y times; n = length
struct It{u32 id;Z c;};                        // an item and how often it is repeated (1 in odd steps)
struct Step{vector<It>l,r;};
struct Frag{vector<Step>s;vector<It>top;};       // empty word: no steps, no top
typedef shared_ptr<Frag> F;
struct Out{u32 end;F f;};

static void die(const char*w){fprintf(stderr,"duo: %s\n",w);abort();}
struct Store{
  vector<Node>a;unordered_map<Key,u32,KH>ix;unordered_map<u32,F>ident; unordered_map<Z,u64,ZH>zi; vector<Z>zs; u64 num(const Z&z){if(z.small()&&!(z.w[0]>>63))return z.w[0];auto i=zi.find(z);if(i!=zi.end())return i->second;zs.push_back(z);return zi[z]=(1ULL<<63)|(zs.size()-1);} Z val(u64 y){return y>>63?zs[y&~(1ULL<<63)]:Z(y);}
  Store(){a.push_back({LEAF,0,0,0});}
  u32 node(int t,u32 x,u64 y,const Z&n){Key k{((u64)t<<32)|x,y};auto i=ix.find(k);if(i!=ix.end())return i->second;
    u32 id=a.size();a.push_back({t,x,y,n});ix.emplace(k,id);return id;}
  u32 leaf(u32 c){return node(LEAF,c,0,1);}
  u32 item(const It&i){ if(i.c==Z(1))return i.id; Z n=a[i.id].n*i.c; return node(RUN,i.id,num(i.c),n);}
  static int bit(u32 id,int h){return mix(((u64)id<<8|h)*0x9E3779B97F4A7C15ULL)>>63;}
  static void push(vector<It>&v,It i){if(!v.empty()&&v.back().id==i.id)v.back().c+=i.c;else v.push_back(i);}
  // one step on s; items still open at the left / right end go to L / R, the rest to the next step
  vector<It> step(int h,const vector<It>&s,bool lo,bool ro,vector<It>&L,vector<It>&R){
    vector<It>o;
    if(!(h&1)){vector<It>v;for(auto&i:s)push(v,i); size_t b=0,e=v.size();
      if(lo&&b<e)L.push_back(v[b++]); if(ro&&b<e)R.push_back(v[--e]);
      for(;b<e;b++)o.push_back({item(v[b]),1});
    }else{size_t b=0,e=s.size(); if(lo&&b<e&&bit(s[b].id,h))L.push_back(s[b++]); if(ro&&b<e&&!bit(s[e-1].id,h))R.push_back(s[--e]);
      while(b<e){if(b+1<e&&!bit(s[b].id,h)&&bit(s[b+1].id,h)){u32 x=s[b].id,y=s[b+1].id;o.push_back({node(PAIR,x,y,a[x].n+a[y].n),1});b+=2;}else o.push_back(s[b++]);}}
    return o;}
  static bool single(int h,const vector<It>&s){if(h&1)return s.size()<=1; for(auto&i:s)if(i.id!=s[0].id)return false; return true;}
  static bool empty(const F&f){return !f||(f->s.empty()&&f->top.empty());}
  F join(const F&A,const F&B){ if(empty(A))return B; if(empty(B))return A;
    F r=make_shared<Frag>(); vector<It>mid; int ha=A->s.size(),hb=B->s.size();
    for(int h=0;;h++){ bool lo=h>=ha,ro=h>=hb; vector<It>s; if(h>250)die("too many steps");
      auto app=[&](const vector<It>&v){for(auto&i:v)if(h&1)s.push_back(i);else push(s,i);};
      if(!lo)app(A->s[h].r); else if(h==ha)app(A->top);
      app(mid);
      if(!ro)app(B->s[h].l); else if(h==hb)app(B->top);
      if(lo&&ro&&single(h,s)){r->top=s;return r;}
      Step t; if(!lo)t.l=A->s[h].l; if(!ro)t.r=B->s[h].r;
      mid=step(h,s,lo,ro,t.l,t.r); r->s.push_back(move(t)); } }
  u32 close(const F&f){ if(empty(f))return 0; vector<It>x,y,n1,n2; int H=f->s.size();
    for(int h=0;h<H;h++){ vector<It>s=x; for(auto&i:f->s[h].l)s.push_back(i); x=step(h,s,false,false,n1,n2);
      s=f->s[h].r; for(auto&i:y)s.push_back(i); y=step(h,s,false,false,n1,n2);}
    for(auto&i:f->top)x.push_back(i); for(auto&i:y)x.push_back(i);
    return parse(x,H);}
  u32 parse(vector<It>x,int h){vector<It>n1,n2; if(x.empty())return 0;
    while(x.size()>1||x[0].c!=Z(1)){x=step(h,x,false,false,n1,n2);h++; if(h>250)die("too many steps");} return x[0].id;}
  Z flen(const F&f){Z n; for(auto&t:f->s){for(auto&i:t.l)n+=a[i.id].n*i.c;for(auto&i:t.r)n+=a[i.id].n*i.c;} for(auto&i:f->top)n+=a[i.id].n*i.c; return n;}
  F power(F f,Z k){ if(empty(f)||k<Z(64))return power0(f,k); if(f->s.empty()&&f->top.size()==1){F r=make_shared<Frag>(*f);r->top[0].c=r->top[0].c*k;return r;}
    F g=power0(f,Z(16)); if(g->top.size()!=1||g->top[0].c<Z(3))return power0(f,k); Z lf=flen(f),lu=a[g->top[0].id].n; if(!lf.small()||!lu.small()){ // j by trial
      u64 j=0; Z t; for(int q=1;q<=16;q++){t+=lf;if(t==lu)j=q;} if(!j)return power0(f,k); return grow(f,g,k,j);} if(lu.w[0]%lf.w[0])return power0(f,k); return grow(f,g,k,lu.w[0]/lf.w[0]); }
  F grow(const F&f,const F&g,Z k,u64 j){ Z m=k-Z(16); u64 e=m.div(j); F h=make_shared<Frag>(*join(g,power0(f,Z(e)))); if(h->top.size()!=1||h->top[0].id!=g->top[0].id)return power0(f,k); h->top[0].c+=m; return h; }
  F power0(F f,Z k){F r;while(!k.zero()){if(k.odd())r=join(r,f);k.div(2);if(!k.zero())f=join(f,f);}return r;}
  F one(u32 c){F f=make_shared<Frag>();f->top.push_back({leaf(c),1});return f;}
  F frag(u32 x){ if(!x)return nullptr; Node n=a[x]; auto i=ident.find(x); if(i!=ident.end())return i->second; // the node's word with open ends
    F f=n.t==LEAF?one(n.x):n.t==PAIR?join(frag(n.x),frag((u32)n.y)):power(frag(n.x),val(n.y)); ident.emplace(x,f); return f;}
};
Store*ST;
typedef unordered_map<string,int> Table; int HK=2; int look(const Table&g,const string&h,int q){auto it=g.find(h+char(65+q)); return it==g.end()?-1:it->second;} void push(string&h,int q,int p){ h+=char('a'+6*q+p); if((int)h.size()>HK)h.erase(0,h.size()-HK); }
int W[6][2],D[6][2],N[6][2]; // D: +1 right
int BAD=2,SHORT=12; const long WALK=2000000,BUDGET=20000;
struct Fail{}; struct Stop{};
struct Side{
  int away; long left_=0,singles=0,tries=0,results=0,joined=0; Z done; mt19937 rng{1}; double tmax=1e9; clock_t t0;
  struct Stretch{ Table g; string h; int changes=0; string cells; string full()const{return cells+'|'+h;} vector<string> content; unordered_map<string,int> cid; unordered_map<U,Out> memo;
    int id(const string&s){auto it=cid.find(s); if(it!=cid.end())return it->second; content.push_back(s); return cid[s]=content.size()-1;}
    void forget(){content.clear();cid.clear();memo.clear();} };
  deque<Stretch> S; vector<int> bad;
  Side(int aw,const string&c){away=aw; Stretch s;  s.cells=c; if(s.cells.empty())s.cells="0"; S.push_back(s); cutall();}
  Out run(Stretch&z,u32 s,u32 n){ U k=((U)s<<32)|n; auto it=z.memo.find(k); if(it!=z.memo.end())return it->second; if(left_--<=0)throw Fail();
    Out r; Node nd=ST->a[n];
    if(nd.t==LEAF){ string t=z.content[s]; int e=nd.x,w=t.find('|'),x=0,q=e/6; string h=t.substr(w+1); t.resize(w); F out;
      for(long i=0;x>=0;i++){ if(i>WALK)throw Fail(); if(x==w){ int p=look(z.g,h,q); if(p<0)throw Fail(); out=ST->join(out,ST->one(6*q+p)); push(h,q,p); q=p; x--; continue;}
        int b=t[x]-'0',p=N[q][b]; if(p<0)throw Fail(); t[x]='0'+W[q][b]; x+=D[q][b]*away; q=p;}
      if(q!=e%6)throw Fail(); r={(u32)z.id(t+'|'+h),out};
    } else if(nd.t==PAIR){ Out u=run(z,s,nd.x),v=run(z,u.end,(u32)nd.y); r={v.end,ST->join(u.f,v.f)}; }
    else { Z ny=ST->val(nd.y); vector<Out>v; unordered_map<u32,int>at; u32 c=s; while(!at.count(c)&&Z(v.size())<ny){at[c]=v.size();v.push_back(run(z,c,nd.x));c=v.back().end;}
      F f; if(Z(v.size())==ny){for(auto&o:v)f=ST->join(f,o.f);r={c,f};}
      else{ int c0=at[c]; u64 cyc=v.size()-c0; Z q=ny-Z(c0); u64 m=q.div(cyc); for(int j=0;j<c0;j++)f=ST->join(f,v[j].f); F g; for(size_t j=c0;j<v.size();j++)g=ST->join(g,v[j].f);
        f=ST->join(f,ST->power(g,q)); c=m?v[c0+m-1].end:v.back().end; for(u64 j=0;j<m;j++)f=ST->join(f,v[c0+j].f); r={c,f}; } }
    results++; return z.memo[k]=r; }
  bool pass(size_t i0,int n){ tries++; left_=BUDGET; vector<int> res; for(size_t i=i0;n>0;i++){ if(i==S.size())return false; try{ Out r=run(S[i],S[i].id(S[i].full()),n); res.push_back(r.end); n=ST->close(r.f);}catch(Fail&){return false;} }
    for(size_t i=0;i<res.size();i++){ const string&c=S[i0+i].content[res[i]]; size_t k=c.find('|'); S[i0+i].h=c.substr(k+1); S[i0+i].cells=c.substr(0,k); } return true;}
  int feed(size_t i,int q,int guess){ if(guess>=0&&pass(i,ST->leaf(6*q+guess)))return guess; int x=0; long st=0;
    while(x>=0){ Stretch&s=S[i];
      if(x==(int)s.cells.size()){ if(i+1==S.size()){ if(x<2*SHORT){s.cells+='0';continue;} Stretch z;  z.cells="0"; S.push_back(z);}
        int p=feed(i+1,q,look(S[i].g,S[i].h,q)); Stretch&t=S[i],&u=S[i+1];
        { int gu=look(t.g,t.h,q); if(gu!=p){ if(gu>=0){t.changes++; size_t ps=0; for(size_t j=0;j<=i;j++)ps+=S[j].cells.size(); if(bad.size()<=ps)bad.resize(ps+1); bad[ps]++;} t.g[t.h+char(65+q)]=p; t.forget(); if(t.changes>BAD){ joined++; push(t.h,q,p); t.cells+=u.cells;t.g=u.g;t.h=u.h;t.changes=u.changes;t.forget();S.erase(S.begin()+i+1); q=p;x--;continue; } } push(t.h,q,p); }
        q=p;x--;continue;}
      int b=s.cells[x]-'0',p=N[q][b]; if(p<0)throw Stop(); if(++st>50000000)throw Stop(); s.cells[x]='0'+W[q][b]; x+=D[q][b]*away; q=p;}
    return q;}
  void cut(){ size_t ps=0; for(size_t i=0;i<S.size();ps+=S[i].cells.size(),i++){ int w=S[i].cells.size(); if(w<3*SHORT)continue; int k=0,bs=1<<30,cn=0; for(int j=SHORT;j<=w-SHORT;j++){ int b=ps+j<bad.size()?bad[ps+j]:0; if(b<bs){bs=b;cn=0;} if(b==bs&&rng()%++cn==0)k=j; } Stretch z; z.g=S[i].g;z.h=S[i].h;S[i].h.clear();z.changes=S[i].changes;z.cells=S[i].cells.substr(k); S[i].cells.resize(k);S[i].g.clear();S[i].changes=0;S[i].forget(); S.insert(S.begin()+i+1,z);} }
  void cutall(){ size_t k; do{k=S.size();cut();}while(S.size()!=k);}
  string cells(){string c; for(auto&s:S)c+=s.cells; return c;}
  void exec(int n){ if((clock()-t0)/1e6>tmax)throw Stop(); if(getenv("VV")){static long ct=0;if(++ct%20==0)fprintf(stderr,"lg %.1f done %.1f S %zu singles %ld joined %ld results %ld nodes %zu t %.1f\n",ST->a[n].n.lg(),done.lg(),S.size(),singles,joined,results,ST->a.size(),(clock()-t0)/1e6);}
    if(pass(0,n)){done+=ST->a[n].n;return;} Node nd=ST->a[n];
    if(nd.t==PAIR){exec(nd.x);exec((u32)nd.y);return;}
    if(nd.t==RUN){Z y=ST->val(nd.y),h=y; h.div(2); u32 l=ST->item({nd.x,h}),r=ST->item({nd.x,y-h}); exec(l);exec(r);return;}
    singles++; string keep=cells(); int r; auto back=[&]{S.clear(); Stretch z; z.cells=keep; S.push_back(z);cutall();}; try{ r=feed(0,nd.x/6,-1);}catch(Stop&){back();throw;} if(r!=(int)nd.x%6){back();throw Stop();} done+=Z(1); cut(); }
};
u32 build(const vector<int>&w){vector<It>x;for(int c:w)x.push_back({ST->leaf(c),Z(1)});return ST->parse(x,0);}
u32 powr(const vector<int>&w,Z k){F f; for(int c:w)f=ST->join(f,ST->one(c)); return ST->close(ST->power(f,k));}
void init(){ delete ST; ST=new Store; }
Z howfar(Side&s,const vector<int>&w,int J,double tmax){ s.t0=clock(); s.tmax=tmax; try{ Z k(1); s.exec(powr(w,k)); for(int j=0;j<J;j++){ s.exec(powr(w,k)); k+=k; } }catch(Stop&){} return s.done; }
bool exact(Side&s,const vector<int>&w,Z n,double tm=1e9){ s.t0=clock(); s.tmax=tm; Z q=n; u64 r=q.div(w.size()); try{ if(!q.zero())s.exec(powr(w,q)); for(u64 i=0;i<r;i++) s.exec(ST->leaf(w[i])); }catch(Stop&){return false;} return true; }
string trim(string c){ while(c.size()>1&&c.back()=='0')c.pop_back(); return c; }
int main(int c,char**v){ if(getenv("HK"))HK=atoi(getenv("HK")); if(getenv("BAD"))BAD=atoi(getenv("BAD")); if(getenv("SHORT"))SHORT=atoi(getenv("SHORT"));
  string M=v[1]; int rounds=atoi(v[2]); long plain=atof(v[3]); double tb=c>4?atof(v[4]):60; int maxP=c>5?atoi(v[5]):600;
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){string x=M.substr(s*7+3*b,3);W[s][b]=x[0]=='1';D[s][b]=x[1]=='L'?-1:1;N[s][b]=x[2]=='-'?-1:x[2]-'A';}
  if(rounds==0){ string R; cin>>R; vector<vector<int>> talks={{5*6+4,3*6+3,4*6+0,6+2},{5*6+5,6+2},{5*6+4,3*6+5,6+2}};
    for(int k=0;k<400;k++){ int bt=-1; string bR; Z bm; for(int a=0;a<3;a++){ init(); Side s(1,R); Z q=howfar(s,talks[a],200,tb); q.div(talks[a].size()); if(q.zero())continue; init(); Side e(1,R); if(!exact(e,talks[a],q*Z(talks[a].size()))){puts("bad");return 1;} if(bm<q){bm=q;bt=a;bR=trim(e.cells());} }
      if(bt<0){ puts("no talk fits"); break;} R=bR; printf("talk %d: %s sweeps, wall %zu\n",bt,bm.dec().c_str(),R.size()); }
    ofstream("r0.out")<<R<<"\n"; return 0; }
  string L,R,st; cin>>L>>R>>st; int q=st[0]-'A'; mt19937 rng(5);
  const long O=1<<22; vector<char> t(2*O); long off=0; // absolute coordinate of cut
  double total=0;
  for(int rd=1;rd<=rounds;rd++){
    fill(t.begin(),t.end(),0); for(size_t i=0;i<L.size();i++)t[O-1-i]=L[i]-'0'; for(size_t i=0;i<R.size();i++)t[O+i]=R[i]-'0';
    // plain run, with crossings between cells x-1|x : store per cut the states
    long x=O; int s=q;
    long lo=O,hi=O; const long span=40000; vector<vector<char>> ev(2*span);
    vector<char> t0=t; bool halt=false; long i;
    for(i=0;i<plain;i++){ int b=t[x],p=N[s][b]; if(p<0){halt=true;break;} t[x]=W[s][b]; long y=x+D[s][b]; s=p; long cutc=(D[s][b],max(x,y))-O+span; if(cutc>=0&&cutc<2*span){ev[cutc].push_back(p); } x=y; lo=min(lo,x);hi=max(hi,x);}
    if(halt){printf("HALT after %ld more steps in round %d\n",i,rd);return 0;}
    // candidate cuts: last half of the crossings periodic
    struct C{long cut;int P;size_t n;}; vector<C> cs;
    for(long k=0;k<2*span;k++){ auto&e=ev[k]; size_t n=e.size(); if(n<60)continue; size_t h=n/2; // period in pairs
      for(int P=1;P<=maxP&&(size_t)(2*P)*4<=n-h;P++){ size_t j=n; bool ok=true; while(j-->h+2*P) if(e[j]!=e[j-2*P]){ok=false;break;} if(ok){cs.push_back({k-span,P,n});break;} } }
    if(cs.empty()){ printf("round %d: no periodic cut after %ld steps (span %ld %ld)\n",rd,plain,lo-O,hi-O); plain*=2; if(plain>4e9)return 1; rd--; continue; }
    // try a sample of candidates with different periods, small time
    // continue from the plain run's end: find last crossing at chosen cut -> simplest: rerun
    sort(cs.begin(),cs.end(),[](const C&a,const C&b){return a.cut<b.cut;});
    if(getenv("CANDS")){ printf("cands:"); for(auto&z:cs)printf(" %ld/%d(%zu)",z.cut,z.P,z.n); puts(""); }
    vector<C> pick; if(cs.size()<=12)pick=cs; else { stable_sort(cs.begin(),cs.end(),[](const C&a,const C&b){return a.P!=b.P?a.P<b.P:a.n>b.n;}); pick.assign(cs.begin(),cs.begin()+12); }
    Z best; C bc{0,0,0}; string bL,bR; int bq=-1; vector<int> bwR,bwL;
    auto prep=[&](C z,string&l,string&r,int&q0,vector<int>&wR,vector<int>&wL,long&used){ // go to half the crossings, entering R
      vector<char> u=t0; long x=O; int s=q; size_t cnt=0,h=z.n/2; auto&e=ev[z.cut+span]; long i=0;
      // crossing directions alternate; the crossing number cnt goes right iff parity fits: start at x>=cut?
      bool startR=(O>=O+z.cut); // head starts in R of cut
      for(;;i++){ int b=u[x],p=N[s][b]; u[x]=W[s][b]; long y=x+D[s][b]; s=p; if(max(x,y)==O+z.cut){cnt++; if(cnt>h&&y>x){x=y;i++;break;}} x=y; }
      used=i; q0=s; l="";r=""; long cc=O+z.cut; for(long k=cc-1;k>=min(lo,O-(long)L.size());k--)l+='0'+u[k]; for(long k=cc;k<=max(hi,O+(long)R.size());k++)r+='0'+u[k]; l=trim(l);r=trim(r);
      size_t a=cnt-1; wR.clear();wL.clear(); for(int k=0;k<z.P;k++){ wR.push_back(6*e[a+2*k]+e[a+2*k+1]); wL.push_back(6*e[a+2*k+1]+e[a+2*k+2]); } };
    long bu=0; if(getenv("CUT")){ long k=atol(getenv("CUT")); vector<C> p2; for(auto&z:cs)if(z.cut==k)p2.push_back(z); pick=p2; if(pick.empty()){puts("no such cut");return 1;} }
    for(auto&z:pick){ string l,r; int q0; vector<int> wR,wL; long used; prep(z,l,r,q0,wR,wL,used); Z m; { init(); Side sr(1,r); m=howfar(sr,wR,450,tb/12); if(getenv("V"))printf(" cut %ld P %d n %zu: R 2^%.1f t %.1f\n",z.cut,z.P,z.n,m.lg(),(clock()-sr.t0)/1e6);} if(m<best)continue; { init(); Side sl(-1,l); exact(sl,wL,m,tb/12); Z m2=sl.done; if(getenv("V"))printf("    L 2^%.1f t %.1f\n",m2.lg(),(clock()-sl.t0)/1e6); if(m2<m)m=m2; } if(best<m){best=m;bc=z;} if(getenv("CUT"))return 0; }
    if(best.zero()||best.lg()<8){ printf("round %d: nothing useful (best 2^%.1f)\n",rd,best.lg()); plain*=2; if(plain>4e9)return 1; rd--; continue; }
    string l,r; long used; vector<int> wR,wL; prep(bc,l,r,bq,wR,wL,used);
    clock_t c0=clock(); init(); Side fr(1,r); Z m=howfar(fr,wR,500,tb*5); double tr=(clock()-c0)/1e6; long sg=fr.singles; bool tout=tr>=tb*5; int nn=ST->a.size(); c0=clock();
    init(); Side fl(-1,l); exact(fl,wL,m); bool byL=fl.done<m; double tl=(clock()-c0)/1e6; long sgl=fl.singles; if(byL){ m=fl.done; init(); Side g(1,r); if(!exact(g,wR,m)){puts("exact run fails");return 1;} fr=g; }
    L=trim(fl.cells()); R=trim(fr.cells()); q=bq; { Z z=m; int rr=z.div(wR.size()); q=wR[rr]/6; } off+=bc.cut;
    printf("round %d: plain %ld, cut %+ld (abs %ld), P %d, ticks %s (2^%.1f)%s %s, L %zu R %zu cells, state %c; R %.1fs %ld singles %zu stretches, L %.1fs %ld singles\n",rd,used,bc.cut,off,bc.P,m.dec().c_str(),m.lg(),byL?" L ends":" R ends",tout?"TIMEOUT":"",L.size(),R.size(),'A'+q,tr,sg,fr.S.size(),tl,sgl);
    { string us; for(int e:wR){us+=char('A'+e/6);us+=char('A'+e%6);us+=' ';} printf("data %ld %s %s\n",used,m.dec().c_str(),us.c_str()); }
    fflush(stdout);
    { ofstream f("st."+to_string(rd)); f<<L<<"\n"<<R<<"\n"<<char('A'+q)<<"\n"; }
  }
}
