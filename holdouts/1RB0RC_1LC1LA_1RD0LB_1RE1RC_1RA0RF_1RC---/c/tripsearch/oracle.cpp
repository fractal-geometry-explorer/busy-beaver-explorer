// Used by search.py. A finite automaton reads the gap list from its far end; the block stack is kept exactly (a pushdown
// system). check() says whether the closed set that the automaton and the four starts of starts.txt span under the trip
// rules contains a tape on which the trip game stops, and if so returns a small set of transitions that already forces it.
#include <bits/stdc++.h>
using namespace std;typedef long long ll;typedef unsigned long long U;
static int n_,PB,PER,dlt[32][5];static bool dead=false; // dlt: -2 undefined, -1 dead (pushing it is a failure), else state; key 0 = undefined sink, key q+1
struct {int nx(int k,int g){if(k==0)return 0;int t=dlt[k-1][g];return t==-2?0:t==-1?-1:t+1;}} S;
typedef vector<unsigned long long> BS;
struct Ctl{int m,o,k;BS u,dl;bool inq=false,init=false;vector<array<int,4>> out;/*target, excl0, reason control(-1: same node), reason node*/unordered_set<int> os;vector<array<int,4>> bot;/*bottom actions: kind,key, reason c,n*/unordered_set<int> bs;};
struct Node{int m,k,b;vector<int> pops;};
vector<Ctl> ct;unordered_map<ll,int> cid;vector<Node> nd;map<array<int,3>,int> nid;deque<int> q;unordered_map<ll,pair<int,int>> pre;int badc=-1,badn=-1;ll items=0;
vector<vector<array<int,2>>> up;vector<vector<int>> kw;set<array<int,3>> es;vector<int> fixd; // gap edges, readers
int ctl(int m,int o,int k){if(m!=7&&k==0)m=6;auto e=cid.insert({((ll)k*400+o)*8+m,(int)ct.size()});if(e.second){ct.push_back({m,o,k});}return e.first->second;}
void put(int c,int n,int pc,int pn){Ctl&z=ct[c];if(z.m==6)return;size_t w=n>>6;if(z.u.size()<=w){z.u.resize(w+1);z.dl.resize(w+1);}unsigned long long b=1ull<<(n&63);if(z.u[w]&b)return;z.u[w]|=b;z.dl[w]|=b;items++;if(!z.inq){z.inq=true;q.push_back(c);}}
void bottom(int kind,int key,int rc,int rn);
void sub(int d,int c,bool x0,int rc,int rn){if(!ct[d].os.insert(c*2+x0).second)return;ct[d].out.push_back({c,x0,rc,rn});auto u=ct[d].u;for(size_t w=0;w<u.size();w++){auto v=u[w];if(!w&&x0)v&=~1ull;while(v){int b=__builtin_ctzll(v);v&=v-1;int n=w*64+b;put(c,n,rc<0?d:rc,rc<0?n:rn);}}}
void addbot(int d,int kind,int key,int rc,int rn){if(!ct[d].bs.insert(key*2+kind).second)return;ct[d].bot.push_back({kind,key,rc,rn});if(ct[d].u.size()&&(ct[d].u[0]&1))bottom(kind,key,rc,rn);}
int push(int k,int g);
int twos(int k,int c){while(c-->0)k=push(k,2);return k;}
int cb(int b){while(b>PB)b-=PER;return b;}
typedef unsigned long long U;
struct NB{BS pb,dp;vector<int> newp;bool inq=false;};vector<NB> nb;deque<int> nq;int hist=0;
BS botc;// controls that hold the bottom
struct Res{BS src;int kind,key;bool fired=false;int c,n;};vector<Res> res;vector<int> r2c;unordered_map<ll,int> rid; // result controls of pops
void ens(BS&b,size_t w){if(b.size()<=w)b.resize(w+8);}
void touch(int n){if(!nb[n].inq){nb[n].inq=true;nq.push_back(n);}}
void addpred(int n,int d){ens(nb[n].pb,d>>6);ens(nb[n].dp,d>>6);U b=1ull<<(d&63);if(nb[n].pb[d>>6]&b)return;nb[n].pb[d>>6]|=b;nb[n].dp[d>>6]|=b;touch(n);}
int mknode(int m,int k,int b){auto e=nid.insert({{m,k,b},(int)nd.size()});if(e.second){nd.push_back({m,k,b});nb.push_back({});}return e.first->second;}
void pushL(int m,int k,int b,int d,int rc,int rn){if(k==0)return;b=cb(b);int n=mknode(m,k,b);int c=ctl(m,0,k);addpred(n,d);put(c,n,rc,rn);}
void popset(int c,int n,const BS&ds){int m=ct[c].m,k=ct[c].k,b=nd[n].b;
 if(k==0)return;if(m==3){int n2=mknode(0,k,cb(b+4));ens(nb[n2].pb,ds.size());ens(nb[n2].dp,ds.size());bool any=false;for(size_t w=0;w<ds.size();w++){U v=ds[w]&~nb[n2].pb[w];if(v){nb[n2].pb[w]|=v;nb[n2].dp[w]|=v;any=true;}}if(any)touch(n2);put(ctl(0,0,k),n2,c,n);return;}
 int t=b/3,r=b%3,c2,kind,key;if(r==0){key=twos(k,t-1);c2=ctl(3,0,key);kind=0;}else if(r==1){key=twos(k,t);c2=ctl(2,0,push(key,1));kind=1;}else{key=twos(k,t);c2=ctl(2,0,push(key,2));kind=0;}
 if(badc>=0)return;auto e=rid.insert({((ll)c2<<22|key)*2+kind,(int)res.size()});if(e.second){res.push_back({{},kind,key,false,c,n});r2c.push_back(c2);}Res*R=&res[e.first->second];int ri=e.first->second;ens(R->src,ds.size());bool bt=false;
 for(size_t w=0;w<ds.size();w++){U v=ds[w]&~res[ri].src[w];if(!v)continue;res[ri].src[w]|=v;if(w<botc.size()&&(v&botc[w]))bt=true;while(v){int x=__builtin_ctzll(v);v&=v-1;sub(w*64+x,c2,1,c,n);}}
 if(bt&&!res[ri].fired){res[ri].fired=true;bottom(kind,key,c,n);}}
void gotbottom(int d){ens(botc,d>>6);botc[d>>6]|=1ull<<(d&63);for(size_t i=0;i<res.size();i++)if(!res[i].fired&&res[i].src.size()>(size_t)(d>>6)&&(res[i].src[d>>6]>>(d&63)&1)){res[i].fired=true;bottom(res[i].kind,res[i].key,res[i].c,res[i].n);}}
void nproc(int n){nb[n].inq=false;auto np=nb[n].newp;nb[n].newp.clear();BS d=nb[n].dp;for(auto&x:nb[n].dp)x=0;bool any=false;for(auto x:d)any|=!!x;auto old=nd[n].pops;for(int c:np)nd[n].pops.push_back(c);
 if(any)for(int c:old)popset(c,n,d);BS all=nb[n].pb;for(int c:np)popset(c,n,all);}
int bc; // control whose set is only the bottom
void bottom(int kind,int key,int rc,int rn){if(kind==0)pushL(0,key,4,bc,rc,rn);else put(ctl(1,4,key),0,rc,rn);}
void go(int c,int g,int k){int m=ct[c].m,o=ct[c].o;if(badc>=0)return;auto rn=[&]{auto&u=ct[c].u;for(size_t w=0;w<u.size();w++)if(u[w])return (int)(w*64+__builtin_ctzll(u[w]));return 0;}();
 if(m>=4){int h=g?g+(m==4?2:1):0;if(h>4){badc=c;badn=rn;return;}sub(c,ctl(2,0,h?push(k,h):k),0,-1,0);return;}
 if(m==0){if(!g)pushL(2,k,5,c,c,rn);if(g==1)sub(c,ctl(4,0,k),0,-1,0);if(g==2)sub(c,ctl(1,3,k),0,-1,0);if(g==3)pushL(0,k,3,c,c,rn);if(g==4)pushL(1,k,4,c,c,rn);}
 else{if(!g)pushL(2,k,o+4,c,c,rn);if(g==1)sub(c,ctl(1,o+2>PB?o+2-PER:o+2,k),0,-1,0);if(g==2)pushL(0,k,o+2,c,c,rn);if(g==3)pushL(1,k,o+3,c,c,rn);if(g==4)pushL(5,k,o+3,c,c,rn);}}
int push(int k,int g){int j=S.nx(k,g);if(j<0){badc=0;return 0;}if(j==0)return 0;if((int)up.size()<=j){up.resize(j+1);kw.resize(j+1);}if(!es.insert({k,g,j}).second)return j;up[j].push_back({g,k});auto w=kw[j];for(int c:w)go(c,g,k);return j;}
bool fin(int k){return k==1;}
void proc(int c){auto dl=ct[c].dl;for(auto&x:ct[c].dl)x=0;ct[c].inq=false;int m=ct[c].m,k=ct[c].k;
 if((int)up.size()<=k){up.resize(k+1);kw.resize(k+1);}
 bool pop=m==2||m==3;if(!pop&&!ct[c].init){ct[c].init=true;kw[k].push_back(c);if(fin(k))go(c,0,k);auto E=up[k];for(auto&e:E)go(c,e[0],e[1]);if(badc>=0)return;}
 auto out=ct[c].out;for(auto&e:out)for(size_t w=0;w<dl.size();w++){auto v=dl[w];if(!w&&e[1])v&=~1ull;if(ct[e[0]].u.size()>w)v&=~ct[e[0]].u[w];while(v){int b=__builtin_ctzll(v);v&=v-1;int n=w*64+b;put(e[0],n,e[2]<0?c:e[2],e[2]<0?n:e[3]);}}
 if(dl.size()&&(dl[0]&1))gotbottom(c);
 if(pop)for(size_t w=0;w<dl.size();w++){auto v=dl[w];while(v){int b=__builtin_ctzll(v);v&=v-1;int n=w*64+b;if(!n)continue;nb[n].newp.push_back(c);touch(n);}}}

static vector<pair<vector<int>,vector<int>>> ST;
static bool eval(){ // true = bad
 // period of the map "push 2" over defined states
 int pre0=0;ll per=1;{for(int q=0;q<n_;q++){vector<int> at(n_,-1);int x=q,t=0;while(x>=0&&at[x]<0){at[x]=t++;x=dlt[x][2];}if(x>=0){pre0=max(pre0,at[x]);per=per/__gcd(per,(ll)(t-at[x]))*(t-at[x]);}else pre0=max(pre0,t);}}
 PER=3*per;PB=3*(pre0+2)+PER+3;
 ct.clear();cid.clear();nd.clear();nid.clear();q.clear();up.clear();kw.clear();es.clear();badc=badn=-1;nd.push_back({9,0,0});nb.clear();nb.push_back({});nq.clear();botc.clear();res.clear();r2c.clear();rid.clear();
 bc=ctl(7,0,0);ct[bc].u={1};ct[bc].dl={0};gotbottom(bc);int ln=0;
 for(auto&[L,G]:ST){int k=1;for(int g:G)k=push(k,g);if(badc>=0)return true;ln++;if(k==0)continue;int d=bc,n=0;for(int b:L){n=nd.size();nd.push_back({8,ln,cb(b)});nb.push_back({});addpred(n,d);d=ctl(7,ln,n);put(d,n,-1,-1);}put(ctl(0,0,k),n,-1,-1);}
 while((q.size()||nq.size())&&badc<0){if(q.empty()){int n=nq.front();nq.pop_front();nproc(n);continue;}int x=q.front();q.pop_front();if(ct[x].m==7){ct[x].inq=false;for(auto&w:ct[x].dl)w=0;ct[x].init=true;continue;}proc(x);}
 return badc>=0;}
extern "C" void setup(const char*f){ifstream i(f);int x;while(i>>x){vector<int>L(x);for(int&b:L)i>>b;int y;i>>y;vector<int>G(y);for(int&g:G)i>>g;ST.push_back({L,G});}}
extern "C" int check(int n,const int*d,int seed,int*keep){n_=n;for(int q=0;q<n;q++)for(int g=1;g<=4;g++)dlt[q][g]=d[q*4+g-1];if(!eval())return 0;
 vector<int> o;for(int i=0;i<4*n;i++){keep[i]=dlt[i/4][i%4+1]!=-2;if(keep[i])o.push_back(i);}mt19937 r(seed);shuffle(o.begin(),o.end(),r);
 for(size_t z=o.size();z>=1;){// chunked deletion
  bool any=false;for(size_t a=0;a<o.size();){size_t e=min(o.size(),a+z);vector<int> sv;for(size_t i=a;i<e;i++){sv.push_back(dlt[o[i]/4][o[i]%4+1]);dlt[o[i]/4][o[i]%4+1]=-2;}if(eval()){o.erase(o.begin()+a,o.begin()+e);any=true;}else{for(size_t i=a;i<e;i++)dlt[o[i]/4][o[i]%4+1]=sv[i-a];a=e;}}
  if(z==1)break;z/=2;}
 for(int i=0;i<4*n;i++)keep[i]=0;for(int i:o)keep[i]=1;return 1;}
