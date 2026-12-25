// closure: tries to close a set of tape patterns made of word runs under the machine. See README.md.
//   g++ -O2 -std=c++17 -o closure closure.cpp;  REAL=n ./closure MACHINE T T1 K C [MAXPAIRS] [SECONDS]
// Counts from T on (T1 for runs of one cell) are kept only modulo P2 (P1, default 6). Each half is a window of K items next to
// the head and a node (the C items below it) that says what may follow; KR, CR set K, C for the right half. The search starts
// from the tape after REAL macro steps of the real run. "CLOSED" would mean no halt from there on; nothing checks it independently.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <map>
#include <set>
#include <unordered_map>
#include <deque>
#include <algorithm>
#include <ctime>
#include <sstream>
using std::string; using std::vector;
static int W[6][2],D[6][2],N[6][2]; static int T=4,T1=17,K=5,C=2,KS[2]={5,5},CS[2]={2,2},LMAX=16; static const int JMAX=12;
struct Item{string w;int n;}; typedef vector<Item> Half; // back = nearest; n==lim(w) means "at least"
static int P1=6,P2=1; static int lim(const string&w){return w.size()==1?T1:T;} static int per(const string&w){return w.size()==1?P1:P2;}
// counts from lim(w) on are kept only modulo per(w)
static bool conc=false; static int red(const string&w,long n){ if(conc)return n;int L=lim(w),p=per(w); return n<L+p?n:L+(n-L)%p;}
static vector<int> scr;static size_t sp; static vector<int> width; static int choose(int k){ if(k==1)return 0; if(sp==scr.size()){scr.push_back(0);width.push_back(k);} width[sp]=k; return scr[sp++]; }
struct Out{int kind;int q;string s;}; static std::unordered_map<string,Out> memo;
static const Out& sim(const string&s,int q,int side){ string k=s+char('A'+q)+char('0'+side); auto it=memo.find(k); if(it!=memo.end())return it->second;
  string t=s; long p=0,n=t.size(); int st=q; Out o; long steps=0; while(true){ if(p<0){o={1,st,t};break;} if(p>=n){o={0,st,t};break;} int c=t[p]-'0'; if(N[st][c]<0){o={2,st,t};break;} t[p]='0'+W[st][c]; p+=(D[st][c]==(side?1:-1))?1:-1; st=N[st][c]; if(++steps>1000000){o={3,st,t};break;} } return memo.emplace(k,o).first->second; }
static bool constant(const string&w){for(char c:w)if(c!=w[0])return false;return true;}
static bool bottom; // the window reaches the end of the tape
static void minus(Item&i,int j){ if(conc){i.n-=j;return;} int L=lim(i.w),p=per(i.w); if(i.n<L){i.n-=j;return;} vector<int> v; for(int t=0;t<=j+1;t++){int x=red(i.w,i.n+t*p-j); if(std::find(v.begin(),v.end(),x)==v.end())v.push_back(x);} i.n=v[choose(v.size())]; }
static void pushch(Half&h,char c){ if(!h.empty()&&h.back().w.size()==1&&h.back().w[0]==c)h.back().n=red(h.back().w,h.back().n+1); else { if(h.empty()&&c=='0'&&bottom)return; h.push_back({string(1,c),1});} }
static char popch(Half&h){ Item&i=h.back(); if(i.w.size()==1){char c=i.w[0]; minus(i,1); if(i.n==0)h.pop_back(); return c;} string w=i.w; minus(i,1); if(i.n==0)h.pop_back(); else if(i.n==1){h.pop_back();for(size_t k=w.size();k-->0;)pushch(h,w[k]);} for(size_t k=w.size();k-->1;)pushch(h,w[k]); return w[0]; }
static void add(Item&a,int n){a.n=red(a.w,a.n+n);}
static void pushrep(Half&h,string w,int n){ size_t t=0,L=w.size(); if(!h.empty()&&h.back().w==w){add(h.back(),n);return;}
  while(!h.empty()&&h.back().w[0]==w[t]&&h.back().w!=w.substr(t)+w.substr(0,t)){ popch(h); t++; if(t==L){n=red(w,n+1);t=0;} if(!h.empty()&&t==0&&h.back().w==w)break; }
  if(t==0&&!h.empty()&&h.back().w==w){add(h.back(),n);return;}
  string r=w.substr(t)+w.substr(0,t); if(!h.empty()&&h.back().w==r)add(h.back(),n); else h.push_back({r,n}); for(size_t k=t;k-->0;)pushch(h,w[k]); }
static void fold(Half&h){ while(true){ string s; size_t i=h.size(); while(i>0&&h[i-1].w.size()==1&&h[i-1].n<T1&&s.size()<=48){s.append(h[i-1].n,h[i-1].w[0]);i--;}
    if(i>0&&h[i-1].w.size()>1){ Item&c=h[i-1]; size_t L=c.w.size(); if(s.size()>=L&&s.compare(s.size()-L,L,c.w)==0){ s.resize(s.size()-L); add(c,1); h.resize(i); for(size_t k=s.size();k-->0;)pushch(h,s[k]); continue; } }
    bool f=false; for(int L=2;L<=LMAX&&!f&&2*L<=(int)s.size();L++) for(size_t p=s.size()-2*L+1;p-->0;){ if(s.compare(p,L,s,p+L,L)==0&&!constant(s.substr(p,L))){ string w=s.substr(p,L),rest=s.substr(p+2*L),pre=s.substr(0,p); h.resize(i); for(size_t k=rest.size();k-->0;)pushch(h,rest[k]); pushrep(h,w,2); for(size_t k=pre.size();k-->0;)pushch(h,pre[k]); f=true;break;} }
    if(!f)return; } }
static void pushstr(Half&h,const string&s){for(size_t k=s.size();k-->0;)pushch(h,s[k]);fold(h);}
static void prim(string&w,long&n){ size_t L=w.size(); for(size_t d=1;d<L;d++)if(L%d==0){bool ok=true;for(size_t k=d;k<L;k++)if(w[k]!=w[k-d]){ok=false;break;} if(ok){n*=L/d;w=w.substr(0,d);return;}} }
static void pushrun(Half&h,string w,int n){ if(n==0)return; // w primitive, n reduced
  if(w.size()==1){ if(h.empty()&&w=="0"&&bottom)return; if(!h.empty()&&h.back().w==w)add(h.back(),n); else h.push_back({w,n}); fold(h); return; }
  if(n==1){pushstr(h,w);return;} pushrep(h,w,n); fold(h); }
static void norm(Half&h){ if(!h.empty()&&h.back().w.size()>1&&h.back().n==1){string w=h.back().w;h.pop_back();pushstr(h,w);} else if(!h.empty()&&h.back().n==0)h.pop_back(); }
struct Cfg{Half h[2];int nd[2];int q,side;}; // nd -1 = end of tape
static int step(Cfg&c){ Half&h=c.h[c.side],&o=c.h[1-c.side]; bool bh=c.nd[c.side]<0,bo=c.nd[1-c.side]<0; if(h.empty())h.push_back({"0",1});
  Item t=h.back(); int L=lim(t.w); string s; const Out*first=nullptr;
  for(int j=1;j<=JMAX;j++){ if(t.n<j)break; s+=t.w; if(s.size()>64)break; const Out&r=sim(s,c.q,c.side); if(r.kind>=2){if(j==1)return r.kind==2?1:2;break;} if(j==1)first=&r;
    if(r.kind==1){ string w=r.s; bottom=bh; minus(h.back(),j); if(h.back().n==0)h.pop_back(); else norm(h); c.q=r.q; c.side=1-c.side; pushstr(h,w); bottom=bh;norm(h);bottom=bo;norm(o); return 0; }
    if(r.q==c.q){ string w(r.s.rbegin(),r.s.rend()),w1=w; vector<std::pair<int,int>> v; int p=per(t.w); for(long x=t.n;x<=(t.n<L||conc?t.n:t.n+200*p);x+=p){ long m=x/j; w1=w; prim(w1,m); std::pair<int,int> y(x%j,red(w1,m)); if(std::find(v.begin(),v.end(),y)==v.end())v.push_back(y); }
      auto y=v[choose(v.size())]; if(y.first==0)h.pop_back();else h.back().n=y.first; bottom=bo; pushrun(o,w1,y.second); bottom=bh; if(y.first!=0){norm(h);fold(h);} norm(h); bottom=bo; norm(o); return 0; } }
  bottom=bh; minus(h.back(),1); if(h.back().n==0)h.pop_back(); string w(first->s.rbegin(),first->s.rend()); c.q=first->q; bottom=bo; pushstr(o,w); norm(o); bottom=bh; norm(h); return 0; }

static string ser(const Half&h){string s;for(auto&i:h){s+=i.w;s+='^';s+=std::to_string(i.n);if(i.n>=lim(i.w))s+='+';s+=' ';}return s;}
typedef unsigned u32; typedef unsigned long u64;
// nodes: what lies below the windows; node 0 = end of the tape. State of the search = (window pair, left node, right node).
static std::set<string>*nrp=0,*realp=0; static void badnode(u32 k); static bool started=false;
struct Node{Half v;int side;std::vector<u32> e;std::vector<u32> dep;}; static vector<Node> nodes(1); static std::map<string,u32> nid;
// For every window pair: the nodes that may lie below the left window and, independently, below the right window. Node 0 = end of the tape.
static u32 node(const Half&v,int side){string s=char('0'+side)+ser(v);auto it=nid.find(s);if(it!=nid.end())return it->second;u32 k=nodes.size();nid[s]=k;Node n;n.v=v;n.side=side;nodes.push_back(n);if(k>65000){printf("too many nodes\n");exit(3);} if(nrp&&started&&!nrp->count(string(1,'0'+side)+ser(v)))badnode(k); return k;}

static vector<Item> itv; static std::unordered_map<string,unsigned short> itid; // interned items
static unsigned short iid(const Item&x){ string k=x.w+"^"+std::to_string(x.n); auto it=itid.find(k); if(it!=itid.end())return it->second; if(itv.empty())itv.push_back({"",0}); unsigned short r=itv.size(); if(itv.size()>65000){printf("too many items\n");exit(3);} itv.push_back(x); itid[k]=r; return r; }
static const int KM=8; struct Key{unsigned short a[2][KM];unsigned char q,side,end,pad;}; // farthest item first, 0 = unused
struct Rf{unsigned short it;bool end;u32 q;};
struct Pair{Key k;signed char ref=-1,bad=0;bool done=false;u32 so=0,sn=0,par=0;vector<unsigned short> S[2];vector<Rf> rf;};
static std::deque<Pair> pr; static vector<u32> ptab; static u64 pmask=0; static u32 cur=0,atp=0;
static u64 kh(const Key&k){ const u64*p=(const u64*)&k; u64 h=0x9e3779b97f4a7c15UL; for(size_t i=0;i<sizeof(Key)/8;i++){h^=p[i];h*=0xff51afd7ed558ccdUL;h^=h>>32;} u32 r=*(const u32*)((const char*)&k+sizeof(Key)-4); h^=r;h*=0xc4ceb9fe1a85ec53UL;h^=h>>29;return h; }
static Key pack(const Cfg&c){ Key k; memset(&k,0,sizeof k); k.q=c.q;k.side=c.side;k.end=(c.nd[0]<0?1:0)|(c.nd[1]<0?2:0); for(int s=0;s<2;s++)for(size_t i=0;i<c.h[s].size();i++)k.a[s][i]=iid(c.h[s][i]); return k; }
static Cfg unpack(const Key&k){ Cfg c;c.q=k.q;c.side=k.side; for(int s=0;s<2;s++){c.nd[s]=(k.end>>s&1)?-1:0; for(int i=0;i<KM&&k.a[s][i];i++)c.h[s].push_back(itv[k.a[s][i]]);} return c; }
static u32 pairOf(const Cfg&c){ Key k=pack(c); if(pr.size()*2>=ptab.size()){ size_t n=std::max<size_t>(1<<16,ptab.size()*2); ptab.assign(n,0);pmask=n-1; for(size_t z=0;z<pr.size();z++){u64 i=kh(pr[z].k)&pmask;while(ptab[i])i=(i+1)&pmask;ptab[i]=z+1;} }
  u64 i=kh(k)&pmask; while(ptab[i]){if(!memcmp(&pr[ptab[i]-1].k,&k,sizeof k))return ptab[i]-1;i=(i+1)&pmask;} pr.emplace_back(); Pair&p=pr.back(); p.k=k;p.par=cur; for(int z=0;z<2;z++)if(p.ref<0&&c.nd[z]>=0&&(int)c.h[z].size()<KS[z])p.ref=z; ptab[i]=pr.size(); return pr.size()-1; }
struct Succ{u32 pair;unsigned short dr[2][KM];}; // dropped items, nearest to the far end first dropped
static std::deque<Succ> pool;
static void trim(Cfg&c,Succ&u){ for(int k=0;k<2;k++){int n=0; while((int)c.h[k].size()>KS[k]){if(n>=KM){printf("too many dropped\n");exit(3);} u.dr[k][n++]=iid(c.h[k][0]);c.h[k].erase(c.h[k].begin());c.nd[k]=0;}} }
static void expand(u32 p){ vector<Succ> out; vector<std::pair<Cfg,int>> st; st.push_back({unpack(pr[p].k),0}); int bad=0;
  while(!st.empty()){ Cfg c0=st.back().first;int dep=st.back().second;st.pop_back(); scr.clear();width.clear();
    while(true){ sp=0; Cfg d=c0; int r=step(d); if(r){bad=r; } else { Succ u; memset(&u,0,sizeof u); trim(d,u); bool ref=false; for(int i=0;i<2;i++)ref|=d.nd[i]>=0&&(int)d.h[i].size()<KS[i];
        bool single=scr.empty(); if(single&&!ref&&!u.dr[0][0]&&!u.dr[1][0]&&dep<500)st.push_back({d,dep+1}); else {u.pair=pairOf(d);out.push_back(u);} }
      scr.resize(sp);width.resize(sp); while(!scr.empty()&&scr.back()+1>=width.back()){scr.pop_back();width.pop_back();} if(scr.empty())break; scr.back()++; } }
  pr[p].so=pool.size();pr[p].sn=out.size();for(auto&u:out)pool.push_back(u);pr[p].bad=bad;pr[p].done=true; }
struct Job{u32 p;unsigned short k,a;}; static std::deque<Job> todo; static long total=0;
static void put(u32 p,int k,u32 a){ auto&v=pr[p].S[k]; auto it=std::lower_bound(v.begin(),v.end(),a); if(it!=v.end()&&*it==a)return; v.insert(it,a); total++; todo.push_back({p,(unsigned short)k,(unsigned short)a}); }
static void refillTo(u32 p,int k,u32 a,u32 b){ const Item x=nodes[a].v.back(); unsigned short xi=iid(x); u32 q=~0u; for(auto&y:pr[p].rf)if(y.it==xi&&y.end==(b==0))q=y.q;
  if(q==~0u){ Cfg c=unpack(pr[p].k); if(!c.h[k].empty()&&c.h[k][0].w==x.w)add(c.h[k][0],x.n);else c.h[k].insert(c.h[k].begin(),x); if(b==0)c.nd[k]=-1; cur=p; q=pairOf(c); pr[p].rf.push_back({xi,b==0,q}); auto o=pr[p].S[1-k]; for(auto z:o)put(q,1-k,z); } put(q,k,b); }
static void link(u32 a,u32 b){ auto&e=nodes[a].e; for(u32 x:e)if(x==b)return; e.push_back(b); auto d=nodes[a].dep; for(u32 p:d)refillTo(p,pr[p].ref,a,b); }
static string showc(const Cfg&c){ string s; if(c.nd[0]>=0)s+=".. "; for(auto&i:c.h[0]){string w(i.w.rbegin(),i.w.rend()); s+=w+"^"+std::to_string(i.n)+(i.n>=lim(w)?"+ ":" ");} s+=c.side?string(1,char('A'+c.q))+"> ":string("<")+char('A'+c.q)+" "; for(size_t k=c.h[1].size();k-->0;){auto&i=c.h[1][k];s+=i.w+"^"+std::to_string(i.n)+(i.n>=lim(i.w)?"+ ":" ");} if(c.nd[1]>=0)s+=".."; return s; }
static string show(u32 p){return showc(unpack(pr[p].k));}
static void badnode(u32 k){}
static void dump(){ if(getenv("ND")){FILE*f=fopen(getenv("ND"),"w");for(size_t z=0;z<nodes.size();z++){fprintf(f,"%zu side %d: %s ->",z,nodes[z].side,ser(nodes[z].v).c_str());for(u32 b:nodes[z].e)fprintf(f," %u",b);fprintf(f,"\n");}fclose(f);} }
int main(int ac,char**av){ const char*M=av[1]; if(ac>2)T=atoi(av[2]); if(ac>3)T1=atoi(av[3]); if(ac>4)K=atoi(av[4]); if(getenv("P1"))P1=atoi(getenv("P1")); if(getenv("P2"))P2=atoi(getenv("P2")); if(ac>5)C=atoi(av[5]); size_t cap=ac>6?atol(av[6]):1000000; double secs=ac>7?atof(av[7]):1e9; KS[0]=K;CS[0]=C;KS[1]=getenv("KR")?atoi(getenv("KR")):K;CS[1]=getenv("CR")?atoi(getenv("CR")):C; if(K>KM){printf("K too large\n");return 3;}
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){const char*x=M+q*7+b*3;if(x[0]=='-')N[q][b]=-1;else{W[q][b]=x[0]-'0';D[q][b]=x[1]=='R'?1:-1;N[q][b]=x[2]-'A';}}
  Cfg c;c.q=0;c.side=1;c.nd[0]=c.nd[1]=-1; long RS=getenv("REAL")?atol(getenv("REAL")):0; conc=true; for(long t=0;t<RS;t++){sp=0;int r=step(c);if(r){printf("the real run stops\n");return 1;}} conc=false; for(int k=0;k<2;k++)for(auto&i:c.h[k])i.n=red(i.w,i.n); printf("start %s\n",showc(c).c_str());
  auto drops=[&](const unsigned short*dr,int k,u32 nd){ for(int z=0;z<KM&&dr[z];z++){ Half v; if(nd)v=nodes[nd].v; v.push_back(itv[dr[z]]); if((int)v.size()>CS[k])v.erase(v.begin()); u32 a=node(v,k); link(a,nd); nd=a; } return nd; };
  { u32 nd[2]={0,0}; for(int k=0;k<2;k++)while((int)c.h[k].size()>KS[k]){unsigned short one[KM]={iid(c.h[k][0])};nd[k]=drops(one,k,nd[k]);c.h[k].erase(c.h[k].begin());c.nd[k]=0;} u32 p=pairOf(c); for(int k=0;k<2;k++)put(p,k,nd[k]); }
  clock_t t0=clock(); double np=5; long i=0;
  while(!todo.empty()){ Job j=todo.front();todo.pop_front(); i++; u32 p=j.p; int k=j.k; u32 a=j.a;
    if(pr[p].ref>=0){ if(pr[p].ref==k){ nodes[a].dep.push_back(p); auto e=nodes[a].e; for(u32 b:e)refillTo(p,k,a,b); } else { auto rf=pr[p].rf; for(auto&y:rf)put(y.q,k,a); } }
    else { if(!pr[p].done){cur=p;expand(p);} if(pr[p].bad){ printf("%s reached: %zu pairs, %ld entries, %zu nodes\n",pr[p].bad==1?"HALT":"LOOP",pr.size(),total,nodes.size()); u32 y=p; for(int n=0;n<(getenv("TR")?atoi(getenv("TR")):400);n++){printf("  %s\n",show(y).c_str()); if(!y)break; y=pr[y].par;} dump(); return 1; }
      size_t ns=pr[p].sn,so=pr[p].so; for(size_t z=0;z<ns;z++){ const Succ u=pool[so+z]; put(u.pair,k,u.dr[k][0]?drops(u.dr[k],k,a):a); } }
    bool over=pr.size()>cap; if((i&1023)==0||over){ double e=double(clock()-t0)/CLOCKS_PER_SEC; if(e>np||over||e>secs){printf("%.0fs %zu pairs, %ld entries, %zu nodes, %zu to do\n",e,pr.size(),total,nodes.size(),todo.size());fflush(stdout);np*=1.5;} if(over||e>secs){ for(size_t z=pr.size()-12;z<pr.size();z++)printf("  %s\n",show(z).c_str()); dump(); return 2;} } }
  printf("CLOSED, no halt: %zu pairs, %ld entries, %zu nodes\n",pr.size(),total,nodes.size()); dump(); }
