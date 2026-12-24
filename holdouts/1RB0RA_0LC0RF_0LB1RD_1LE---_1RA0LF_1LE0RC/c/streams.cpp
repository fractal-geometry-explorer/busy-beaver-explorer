// Carry streams in compressed form (py/streams.py).  A stream is an eventually periodic word u v v v ... of carry
// symbols.  A word is parsed bottom-up in a way that depends only on its content: in even steps every maximal run
// x x ... x becomes one node, in odd steps neighbours x y with bits 0, 1 (pseudo-random, one per node and step) become
// one node, until one node is left.  Equal pieces are therefore parsed alike wherever they stand, except near their
// ends, and are stored once.  A Frag is a word whose neighbours are not known yet: for each step the few items at
// both ends whose parsing may still change, and the undecided top.  Joining two of them takes one pass over the steps.
// A word of the wall is a finite transducer; its action on a node is computed once per (node, state).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <unordered_map>
#include <vector>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef unsigned __int128 u128;
static u64 mix(u64 x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;return x^(x>>33);}
struct Key{u64 a,b;bool operator==(const Key&o)const{return a==o.a&&b==o.b;}};
struct KH{size_t operator()(const Key&k)const{return mix(k.a*0x9E3779B97F4A7C15ULL+mix(k.b));}};
enum{LEAF,PAIR,RUN};
struct Node{int t;u32 x;u64 y;u64 n;};          // LEAF: symbol x; PAIR: x, y; RUN: x repeated y times; n = length
struct It{u32 id;u64 c;};                        // an item and how often it is repeated (1 in odd steps)
struct Step{vector<It>l,r;};
struct Frag{vector<Step>s;vector<It>top;};       // empty word: no steps, no top
typedef shared_ptr<Frag> F;
struct Out{u32 end;F f;};
struct Cnt{u32 end;u64 c;};
struct Level{u32 ns;vector<uint16_t>nxt,out;unordered_map<u64,Cnt>m;unordered_map<u64,Out>g;};
static void die(const char*w){fprintf(stderr,"streams: %s\n",w);abort();}
struct Store{
  vector<Node>a;unordered_map<Key,u32,KH>ix;vector<Level*>lev;Level ident;
  Store(){a.push_back({LEAF,0,0,0});}
  ~Store(){for(auto*l:lev)delete l;}
  u32 node(int t,u32 x,u64 y,u64 n){Key k{((u64)t<<32)|x,y};auto i=ix.find(k);if(i!=ix.end())return i->second;
    if(n>>62)die("period over 2^62"); u32 id=a.size();a.push_back({t,x,y,n});ix.emplace(k,id);return id;}
  u32 leaf(u32 c){return node(LEAF,c,0,1);}
  u32 item(const It&i){ if(i.c==1)return i.id; if((u128)a[i.id].n*i.c>>62)die("period over 2^62"); return node(RUN,i.id,i.c,a[i.id].n*i.c);}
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
    while(x.size()>1||x[0].c>1){x=step(h,x,false,false,n1,n2);h++; if(h>250)die("too many steps");} return x[0].id;}
  F power(F f,u64 k){F r;while(k){if(k&1)r=join(r,f);k>>=1;if(k)f=join(f,f);}return r;}
  F one(u32 c){F f=make_shared<Frag>();f->top.push_back({leaf(c),1});return f;}
  Out go(Level&L,u32 st,u32 x){ if(!x)return{st,nullptr}; u64 key=((u64)x<<16)|st; auto i=L.g.find(key); if(i!=L.g.end())return i->second;
    Node n=a[x]; Out r;
    if(n.t==LEAF){u32 k=n.x*L.ns+st,o=L.out[k]; r={L.nxt[k],o==65535?nullptr:one(o)};}
    else if(n.t==PAIR){Out p=go(L,st,n.x),q=go(L,p.end,(u32)n.y); r={q.end,join(p.f,q.f)};}
    else{vector<Out>v;vector<int>at(L.ns,-1);u32 s=st;while(at[s]<0&&v.size()<n.y){at[s]=v.size();v.push_back(go(L,s,n.x));s=v.back().end;}
      F f; u64 done=v.size();
      if(done==n.y){for(auto&o:v)f=join(f,o.f);r={s,f};}
      else{int c0=at[s];u64 cyc=done-c0,q=(n.y-c0)/cyc,m=(n.y-c0)%cyc; for(int j=0;j<c0;j++)f=join(f,v[j].f);
        F c;for(u64 j=c0;j<done;j++)c=join(c,v[j].f); f=join(f,power(c,q)); s=m?v[c0+m-1].end:v[done-1].end; for(u64 j=0;j<m;j++)f=join(f,v[c0+j].f); r={s,f};}}
    L.g.emplace(key,r); return r;}
  Cnt ask(Level&L,u32 st,u32 x){ if(!x)return{st,0}; Node n=a[x]; if(n.t==LEAF){u32 k=n.x*L.ns+st;return{L.nxt[k],(u64)(L.out[k]!=65535)};}
    u64 key=((u64)x<<16)|st; auto i=L.m.find(key); if(i!=L.m.end())return i->second; Cnt r;
    if(n.t==PAIR){Cnt p=ask(L,st,n.x),q=ask(L,p.end,(u32)n.y);r={q.end,p.c+q.c};} else r=rep(L,st,n.x,n.y);
    L.m.emplace(key,r);return r;}
  Cnt rep(Level&L,u32 st,u32 x,u64 k){ // x repeated k times
    vector<u64>acc;vector<u32>ss;vector<int>at(L.ns,-1);u32 s=st;u64 c=0;
    while(at[s]<0&&ss.size()<k){at[s]=ss.size();ss.push_back(s);acc.push_back(c);Cnt q=ask(L,s,x);c+=q.c;s=q.end;}
    if(ss.size()==k)return{s,c}; int c0=at[s];u64 cyc=ss.size()-c0,per=c-acc[c0],q=(k-c0)/cyc,m=(k-c0)%cyc; return{ss[c0+m],q*per+acc[c0+m]};}
  Level&id(){ return ident; }
  F frag(u32 x){ if(!x)return nullptr; Node n=a[x]; auto i=ident.g.find(x); if(i!=ident.g.end())return i->second.f; // the node's word with open ends
    F f=n.t==LEAF?one(n.x):n.t==PAIR?join(frag(n.x),frag((u32)n.y)):power(frag(n.x),n.y); ident.g.emplace(x,Out{0,f}); return f;}
  F cut(u32 x,u64 n,bool tail){ if(n==0)return tail?frag(x):nullptr; if(n>=a[x].n)return tail?nullptr:frag(x); Node p=a[x];
    if(p.t==PAIR){u32 l=p.x,r=(u32)p.y;u64 ln=a[l].n; if(tail)return n<ln?join(cut(l,n,true),frag(r)):cut(r,n-ln,true); return n<=ln?cut(l,n,false):join(frag(l),cut(r,n-ln,false));}
    u64 ln=a[p.x].n,q=n/ln,m=n%ln; if(!tail)return join(power(frag(p.x),q),cut(p.x,m,false));
    return m?join(cut(p.x,m,true),power(frag(p.x),p.y-q-1)):power(frag(p.x),p.y-q);}
};
struct Frags{vector<F>v;};
extern "C"{
void*st_new(){return new Store;}
void st_free(void*s){delete(Store*)s;}
u64 st_nodes(void*s){return ((Store*)s)->a.size();}
u64 st_len(void*s,u32 x){return ((Store*)s)->a[x].n;}
u32 st_base(void*s,u32 x){Node&n=((Store*)s)->a[x];return n.t==RUN?n.x:x;}        // y if x = y y ... y
u32 st_cat(void*sv,u32 x,u32 y){Store&S=*(Store*)sv;u32 r=S.close(S.join(S.frag(x),S.frag(y)));S.ident.g.clear();return r;}
u32 st_cut(void*sv,u32 x,u64 n,int tail){Store&S=*(Store*)sv;u32 r=S.close(S.cut(x,n,tail));S.ident.g.clear();return r;}
u32 st_word(void*sv,const uint16_t*w,u64 n){Store&S=*(Store*)sv;vector<It>x;for(u64 i=0;i<n;i++)x.push_back({S.leaf(w[i]),1});return S.parse(x,0);}
void st_read(void*sv,u32 x,uint16_t*w){Store&S=*(Store*)sv;vector<It>k;if(x)k.push_back({x,1});
  while(!k.empty()){It y=k.back();k.pop_back();Node n=S.a[y.id];if(y.c>1)k.push_back({y.id,y.c-1});
    if(n.t==LEAF)*w++=n.x;else if(n.t==PAIR){k.push_back({(u32)n.y,1});k.push_back({n.x,1});}else k.push_back({n.x,n.y});}}
int st_first(void*sv,u32 x,uint16_t*sym,u64*pos){Store&S=*(Store*)sv;vector<char>seen(S.a.size(),0),got(65536,0);int c=0;
  vector<pair<u32,u64>>k;if(x)k.push_back({x,0});
  while(!k.empty()){auto y=k.back();k.pop_back();if(seen[y.first])continue;seen[y.first]=1;Node n=S.a[y.first];
    if(n.t==LEAF){if(!got[n.x]){got[n.x]=1;sym[c]=n.x;pos[c++]=y.second;}}
    else if(n.t==PAIR){k.push_back({(u32)n.y,y.second+S.a[n.x].n});k.push_back({n.x,y.second});}else k.push_back({n.x,y.second});}
  return c;}
int lv_new(void*sv,u32 nc,u32 ns,const uint16_t*nxt,const uint16_t*out){Store&S=*(Store*)sv;Level*L=new Level;L->ns=ns;L->nxt.assign(nxt,nxt+nc*ns);L->out.assign(out,out+nc*ns);
  S.lev.push_back(L);return S.lev.size()-1;}
void*fr_new(){return new F;}
void fr_free(void*f){delete(F*)f;}
u32 fr_close(void*sv,void*f){return ((Store*)sv)->close(*(F*)f);}
// append the output of level id on x from state st to the word f; returns the end state, *c = symbols passed on
u32 lv_run(void*sv,int id,u32 st,u32 x,void*f,u64*c){Store&S=*(Store*)sv;Level&L=*S.lev[id];*c=S.ask(L,st,x).c;Out o=S.go(L,st,x);*(F*)f=S.join(*(F*)f,o.f);return o.end;}
void lv_done(void*sv,int id){unordered_map<u64,Out>().swap(((Store*)sv)->lev[id]->g);}
void lv_free(void*sv,int id){Store&S=*(Store*)sv;delete S.lev[id];S.lev[id]=nullptr;}
// state and number passed on after the first n symbols of x
u64 lv_part(void*sv,int id,u32 st,u32 x,u64 n,u32*end){Store&S=*(Store*)sv;Level&L=*S.lev[id];u64 c=0;
  while(n){Node p=S.a[x];if(n==p.n){Cnt q=S.ask(L,st,x);st=q.end;c+=q.c;break;}
    if(p.t==PAIR){u64 ln=S.a[p.x].n;if(n<=ln)x=p.x;else{Cnt q=S.ask(L,st,p.x);st=q.end;c+=q.c;n-=ln;x=(u32)p.y;}}
    else{u64 ln=S.a[p.x].n;Cnt q=S.rep(L,st,p.x,n/ln);if(n/ln){st=q.end;c+=q.c;}n%=ln;x=p.x;}}
  *end=st;return c;}
// how many symbols of x are read when the k-th one passes
u64 lv_place(void*sv,int id,u32 st,u32 x,u64 k){Store&S=*(Store*)sv;Level&L=*S.lev[id];u64 c=0;
  for(;;){Node p=S.a[x];if(p.t==LEAF)return c+1; u64 ln=S.a[p.x].n;
    if(p.t==PAIR){Cnt q=S.ask(L,st,p.x);if(k<=q.c)x=p.x;else{k-=q.c;c+=ln;st=q.end;x=(u32)p.y;}}
    else{u64 lo=0,hi=p.y; // most repeats with fewer than k passed
      while(hi-lo>1){u64 m=lo+(hi-lo)/2;if(S.rep(L,st,p.x,m).c<k)lo=m;else hi=m;}
      if(lo){Cnt q=S.rep(L,st,p.x,lo);st=q.end;k-=q.c;c+=lo*ln;}x=p.x;}}}
}
