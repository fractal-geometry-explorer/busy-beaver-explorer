// The machine 1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB--- as a one-way cascade of cells, run exactly and compressed to its halt.
//
// Whenever the head enters a cell from the right (in state A, C, D, E or F: a letter), it comes back to the right in a
// state that depends only on the letter and, for E, on the cell. So each cell turns the word of letters it receives into
// the word it sends on to the left. A blank block of 2^S cells is a binary tree with equal subtrees shared; what a tree
// does with a letter (repeated 2^j times) is kept in a table. An E is written E if the receiving cell holds 0 and e if
// it holds 1; the sender guesses, and the receiver corrects a wrong guess. X = CACE, Y = ECAC.
//
//   g++ -O2 -std=c++20 -o cascade cascade.cpp
//   ./cascade word 2156 > w0.txt                                      the word the right part sends to the left
//   ./cascade run w0.txt DIR 4 40 800 99999 50 > run.log              the blocks, to the halt and until no letter is left (DIR must exist)
//   ./cascade exact DIR run.log                                       the exact number of steps left of the start up to the halt
//   ./cascade probe WORD S GUESSES p1 p2 ...                          steps in a blank block of 2^S cells until the p-th letter leaves it
// run: blocks of 2^S cells with 4*2^S <= depth, table cleared at 40 million entries, 800 s at most, w0 kept in one piece.
#include <bits/stdc++.h>
using namespace std;typedef uint32_t u32;typedef uint64_t u64;typedef long long ll;
enum{A,C,D,F,E0,E1,X,Y,NT};static const char*NM="ACDFEeXY";
static inline u64 mix(u64 x){x^=x>>31;x*=0x7fb5d329728ea185ULL;x^=x>>27;x*=0x81dadef4bc2dd44dULL;x^=x>>33;return x;}
struct Tab{vector<u64> k;vector<u32> v;size_t n=0,m;Tab(){m=(1<<16)-1;k.assign(m+1,~0ull);v.assign(m+1,0);}
 u32*get(u64 x){size_t i=mix(x)&m;while(k[i]!=~0ull){if(k[i]==x)return &v[i];i=(i+1)&m;}return 0;}
 void put(u64 x,u32 y){if(2*n>m){Tab t;t.m=2*m+1;t.k.assign(t.m+1,~0ull);t.v.assign(t.m+1,0);for(size_t i=0;i<=m;i++)if(k[i]!=~0ull)t.put(k[i],v[i]);swap(k,t.k);swap(v,t.v);m=t.m;}
  size_t i=mix(x)&m;while(k[i]!=~0ull)i=(i+1)&m;k[i]=x;v[i]=y;n++;}};
typedef vector<pair<int,ll>> Wd; // runs
struct VH{size_t operator()(const Wd&w)const{u64 h=1;for(auto&[a,b]:w)h=mix(h*31+a+((u64)b<<3));return h;}};
unordered_map<Wd,u32,VH> wi;vector<const Wd*> wl;
static u32 wid(const Wd&w){auto it=wi.emplace(w,wl.size());if(it.second)wl.push_back(&it.first->first);return it.first->second;}
static void push(Wd&w,int t,ll n){if(!n)return;if(w.size()&&w.back().first==t){w.back().second+=n;}else w.push_back({t,n});
 if(t==E0&&n==1){size_t s=w.size();if(s>=4&&w[s-1].second==1&&w[s-2].first==C&&w[s-2].second==1&&w[s-3].first==A&&w[s-3].second==1&&w[s-4].first==C){ll c=--w[s-4].second;w.resize(c?s-3:s-4);push(w,X,1);}}}
static void pushy(Wd&w){size_t s=w.size();if(s>=4&&w[s-1]==make_pair((int)C,1ll)&&w[s-2]==make_pair((int)A,1ll)&&w[s-3]==make_pair((int)C,1ll)&&w[s-4].first==E0){ll c=--w[s-4].second;w.resize(c?s-3:s-4);push(w,Y,1);}}
static void app(Wd&w,const Wd&u){for(auto&[t,n]:u){push(w,t,n);if(t==C&&n==1)pushy(w);}}
vector<u64> nd={0,0};vector<uint8_t> lv={0,0};Tab nt;
static u32 mk(u32 a,u32 b){u64 x=((u64)a<<32)|b;u32*p=nt.get(x);if(p)return *p;u32 id=nd.size();nd.push_back(x);lv.push_back(lv[a]+1);nt.put(x,id);return id;} // a = right half (met first)
enum{OK,BAD,HLT}; // BAD: the word contradicts the first cell (E0 on 1 or E1 on 0)
static ll len(const Wd&w);typedef unsigned __int128 u128;struct Res{u32 n,w;uint8_t st;u128 c=0;};static u128 CC=0; // c: steps made inside the block
Tab mt;vector<Res> rs;typedef vector<ll> G; // positions (among the E letters sent out) that are E1
struct GK{u32 n;int t;G g;bool operator==(const GK&o)const{return n==o.n&&t==o.t&&g==o.g;}};struct GH{size_t operator()(const GK&a)const{u64 h=mix(((u64)a.n<<8)|a.t);for(ll x:a.g)h=mix(h*3+x);return h;}};unordered_map<GK,Res,GH> gm;
static u64 confl=0;static int V=0;
static Res FG(u32 n,int t,const G&g);
static ll nE(const Wd&w){ll c=0;for(auto&[t,n]:w)if(t==E0||t==E1||t==X||t==Y)c+=n;return c;}
static Res Fn(u32 n,int t,int j);
// feed word u to block b, default guesses. appends output to o. returns status; pos = index (among E letters of u) of the contradiction
static int letters(int t,int*o);
static int feed(u32&b,const Wd&u,Wd&o,ll*pos){ll e=0;
 for(auto&[t,n]:u){ll rem=n;int s=0;bool st0=true;while(rem){int j;if(st0&&V){st0=false;if(t==D){s=V&4?2:1;if((V&2)&&rem>=2){u32 q=b;while(lv[q])q=nd[q]>>32;if(q==1){Res r1=Fn(b,t,0);if(r1.st==OK){b=r1.n;CC+=r1.c;app(o,*wl[r1.w]);rem--;}}}}}
   j=s;if((2ll<<j)<=rem-(1ll<<j)||rem==(1ll<<j))s++;else{j=63-__builtin_clzll(rem);if(j>s)j=s;s=j;}
   Res r=Fn(b,t,j);
   if(r.st!=OK){if(!pos)return r.st; // refine to single letters
     while(r.st!=OK&&j>0){j--;Res q=Fn(b,t,j);if(q.st==OK){b=q.n;CC+=q.c;app(o,*wl[q.w]);rem-=1ll<<j;if(t==E0||t==E1||t==X||t==Y)e+=1ll<<j;r=Fn(b,t,j);}else r=q;}
     if(r.st!=OK&&t>=X){int yy[4];letters(t,yy);for(int y:yy){Res q=Fn(b,y,0);if(q.st!=OK){if(q.st==HLT)CC+=q.c,app(o,*wl[q.w]);*pos=e;return q.st;}b=q.n;CC+=q.c;app(o,*wl[q.w]);}rem--;e++;s=0;st0=true;continue;}
     if(r.st!=OK){if(r.st==HLT)CC+=r.c,app(o,*wl[r.w]);*pos=e;return r.st;}
     continue;}
   b=r.n;CC+=r.c;app(o,*wl[r.w]);rem-=1ll<<j;if(t==E0||t==E1||t==X||t==Y)e+=1ll<<j;}}
 return OK;}
static int letters(int t,int*o){if(t==Y){o[0]=E0;o[1]=C;o[2]=A;o[3]=C;return 4;}if(t==X){o[0]=C;o[1]=A;o[2]=C;o[3]=E0;return 4;}o[0]=t;return 1;}
static G shft(const G&g,ll k){G r;for(ll x:g)if(x>=k)r.push_back(x-k);return r;}
// feed with outer guesses g
static int feedg(u32&b,const Wd&u,Wd&o,G g,ll*pos){ll e=0;for(auto&[t,n]:u){ll rem=n;while(rem){if(g.empty()){ // plain from here on
    Wd rest;bool on=false;for(auto&r:u){if(&r.first==&t){rest.push_back({t,rem});on=true;}else if(on)rest.push_back(r);}ll p=-1;int st=feed(b,rest,o,&p);*pos=e+p;return st;}
   bool done=false;for(int j=63-__builtin_clzll(rem);j>=0;j--){Res r=Fn(b,t,j);if(r.st!=OK)continue;ll k=nE(*wl[r.w]);if(k>g[0])continue;b=r.n;CC+=r.c;g=shft(g,k);app(o,*wl[r.w]);rem-=1ll<<j;if(t==E0||t==E1||t==X||t==Y)e+=1ll<<j;done=true;break;}
   if(done)continue;
   int y[4],k=letters(t,y);for(int q=0;q<k;q++){Res r=FG(b,y[q],g);if(r.st!=OK){if(r.st==HLT)CC+=r.c,app(o,*wl[r.w]);*pos=e;return r.st;}b=r.n;CC+=r.c;g=shft(g,nE(*wl[r.w]));app(o,*wl[r.w]);if(y[q]==E0||y[q]==E1)e++;}rem--;}}return OK;}
static bool flip(G&g,ll pos){if(binary_search(g.begin(),g.end(),pos)){puts("both guesses fail");exit(1);}while(g.size()&&g.back()>pos)g.pop_back();g.push_back(pos);confl++;return true;}
static Res FG(u32 n,int t,const G&g){ // one letter
 if(g.empty())return Fn(n,t,0);GK key{n,t,g};auto it=gm.find(key);if(it!=gm.end())return it->second;Res r{n,0,OK};u128 tc=0,sv=CC;
 if(!lv[n]){if(n==1&&t==D&&g[0]==0)r={1,wid({{E1,1},{C,1}}),OK};else r=Fn(n,t,0);}
 else{u32 a=nd[n]>>32,b=(u32)nd[n];G ig;for(;;){Res x=FG(a,t,ig);if(x.st==BAD){r.st=BAD;break;}u32 b2=b;Wd o;ll pos=-1;CC=0;int s=feedg(b2,*wl[x.w],o,g,&pos);tc=x.c+CC;
   if(s==BAD){flip(ig,pos);continue;}
   r.st=s==HLT||x.st==HLT?HLT:OK;r.n=r.st==OK?mk(x.n,b2):n;r.w=wid(o);break;}}
 if(!lv[n])tc=1+len(*wl[r.w]);r.c=tc;CC=sv;
 gm[key]=r;return r;}
static ll len(const Wd&w);
static Res Fn(u32 n,int t,int j){u64 key=((u64)n<<16)|(t<<8)|j;u32*p=mt.get(key);if(p)return rs[*p];Res r{n,wid({}),OK};u128 tc=0,sv=CC;
 if(!lv[n]&&j==0&&t<X){
  if(n==0){if(t==A||t==E0)r.n=1;else if(t==C)r.w=wid({{A,1}});else if(t==D){r.n=1;r.w=wid({{C,1},{A,1},{C,1}});}else if(t==E1)r.st=BAD;}
  else{if(t==A)r.w=wid({{A,1},{C,1}});else if(t==C){r.n=0;r.w=wid({{D,1}});}else if(t==D){r.n=0;r.w=wid({{E0,1}});}else if(t==E1)r.w=wid({{F,1},{C,1}});else if(t==E0)r.st=BAD;else r.st=HLT;}}
 else if(!lv[n]){ // a run on one cell
  Wd o;u32 b=n;int s=OK;if(j==0){int yy[4];letters(t,yy);for(int y:yy){Res x=Fn(b,y,0);tc+=x.c;s=x.st;app(o,*wl[x.w]);if(s!=OK)break;b=x.n;}}
  else for(int h=0;h<2;h++){Res x=Fn(b,t,j-1);tc+=x.c;s=x.st;app(o,*wl[x.w]);if(s!=OK)break;b=x.n;}
  r={b,wid(o),(uint8_t)s};}
 else{u32 a=nd[n]>>32,b=(u32)nd[n];Res x=Fn(a,t,j);bool fine=false;
  if(x.st==OK){u32 b2=b;Wd o;CC=0;int s=feed(b2,*wl[x.w],o,0);if(s==OK){r={mk(x.n,b2),wid(o),OK};tc=x.c+CC;fine=true;}}
  if(!fine){ if(j>0){Wd o;u32 q=n;int s=OK;for(int h=0;h<2;h++){Res y=Fn(q,t,j-1);tc+=y.c;s=y.st;app(o,*wl[y.w]);if(s!=OK)break;q=y.n;}r={q,wid(o),(uint8_t)s};}
   else if(t>=X){Wd o;u32 q=n;int s=OK;int yy[4];letters(t,yy);for(int l:yy){Res y=Fn(q,l,0);tc+=y.c;s=y.st;app(o,*wl[y.w]);if(s!=OK)break;q=y.n;}r={q,wid(o),(uint8_t)s};}
   else{G ig;for(;;){Res x=FG(a,t,ig);if(x.st==BAD){r.st=BAD;break;}u32 b2=b;Wd o;ll pos=-1;CC=0;int s=feed(b2,*wl[x.w],o,&pos);tc=x.c+CC;
     if(s==BAD){flip(ig,pos);continue;}
     r.st=s==HLT||x.st==HLT?HLT:OK;r.n=r.st==OK?mk(x.n,b2):n;r.w=wid(o);break;}}}}
 if(!lv[n]&&j==0&&t<X)tc=1+len(*wl[r.w]);r.c=tc;CC=sv;
 mt.put(key,rs.size());rs.push_back(r);return r;}
static ll len(const Wd&w){ll s=0;for(auto&[t,n]:w)s+=n*(t>=X?4:1);return s;}
static void reset(){vector<u64> a={0,0};nd.swap(a);vector<uint8_t> b={0,0};lv.swap(b);nt=Tab();mt=Tab();vector<Res>().swap(rs);unordered_map<GK,Res,GH>().swap(gm);wl.clear();wi.clear();wid({});}
static Wd parse(const char*fn){Wd w;ifstream f(fn);string t;while(f>>t){int k=strchr(NM,t[0])-NM;w.push_back({k,atoll(t.c_str()+1)});}return w;}
static void dump(const string&fn,const Wd&w){FILE*f=fopen(fn.c_str(),"w");for(auto&[t,n]:w)fprintf(f,"%c%lld ",NM[t],n);fprintf(f,"\n");fclose(f);}
typedef vector<Wd> Sg;
static ll lenS(const Sg&w){ll s=0;for(auto&x:w)s+=len(x);return s;}
static size_t runsS(const Sg&w){size_t s=0;for(auto&x:w)s+=x.size();return s;}
static void dumpS(const string&fn,const Sg&w){FILE*f=fopen(fn.c_str(),"w");for(auto&x:w){for(auto&[t,n]:x)fprintf(f,"%c%lld ",NM[t],n);fprintf(f,"\n");}fclose(f);}
static void dumpG(const string&fn,const G&g){FILE*f=fopen(fn.c_str(),"w");for(ll x:g)fprintf(f,"%lld ",x);fprintf(f,"\n");fclose(f);}
static Sg load(const string&fn){Sg r;ifstream f(fn);string l;while(getline(f,l)){Wd w;stringstream q(l);string t;while(q>>t){int k=strchr(NM,t[0])-NM;w.push_back({k,atoll(t.c_str()+1)});}r.push_back(w);}return r;}
int seg=-1;
static string dec(u128 x){string s;do{s+=char('0'+(int)(x%10));x/=10;}while(x);reverse(s.begin(),s.end());return s;}
static int runS(const Sg&W,int S,G g,Sg&o,ll&pos){CC=0;u32 b=0;for(int i=0;i<S;i++)b=mk(b,b);o.clear();ll e=0;for(size_t i=0;i<W.size();i++){Wd x;ll p=-1;int st=feedg(b,W[i],x,g,&p);o.push_back(x);if(st!=OK){pos=e+p;seg=i;return st;}e+=nE(W[i]);g=shft(g,nE(x));}return OK;}
static int run(int c,char**v){string dir=v[2];int SUB=atoi(v[3]);size_t CAP=atof(v[4])*1e6;double TL=atof(v[5]);clock_t t0=clock();wid({});
 ll depth=0;int k=0;Sg w;
 if(c==8&&string(v[1])!="resume"){Wd w0=parse(v[1]);int G0=atoi(v[6]),ST=atoi(v[7]);w.push_back({});ll n=0,lim=G0;for(auto&[t,m]:w0)for(ll i=0;i<m;i++){int y[4],q=letters(t,y);for(int a=0;a<q;a++){if(n==lim){w.push_back({});lim+=ST;}Wd one={{y[a],1}};app(w.back(),one);n++;}}}
 else{k=atoi(v[6]);depth=atoll(v[7]);w=load(dir+"/w"+to_string(k));}
 Sg in;G g,gc;u128 tot=0,cin=0;int sz=0;bool have=false,halted=false,inh=false;size_t total=0;
 for(;;){int S=4;while((1ll<<(S+1))*SUB<=depth)S++;if(rs.size()>CAP){total+=rs.size();reset();}
  if((double)(clock()-t0)/CLOCKS_PER_SEC>TL){printf("time: resume with %d %lld\n",have?k-1:k,have?depth-(1ll<<sz):depth);return 2;}
  Sg o;ll pos=-1;int st;u128 cc=0;
  for(;;){st=runS(w,S,gc,o,pos);cc=CC;if(st==OK)break;int S2=S;while((1ll<<(S2+1))*SUB<=depth+(1ll<<S))S2++;Sg o2;ll p2=-1;int sg=seg;if(runS(o,S2,{},o2,p2)==BAD){flip(gc,p2);continue;}seg=sg;break;}
  if(st==BAD){if(!have){printf("contradiction with the given word at E number %lld\n",pos);return 1;}
   flip(g,pos);Sg o2;ll p2=-1;int s2=runS(in,sz,g,o2,p2);if(s2!=(inh?HLT:OK)){printf("rerun failed %d\n",s2);return 1;}w=o2;cin=CC;gc.clear();continue;}
  if(st==HLT){printf("HALT below depth %lld in a block of 2^%d, letter group %d of %zu (E number %lld); word there %lld letters, %zu runs; sent on before the halt: %lld letters\n",depth,S,seg,w.size(),pos,lenS(w),runsS(w),lenS(o));halted=true;}
  if(have)tot+=cin;cin=cc;if(have)dumpG(dir+"/g"+to_string(k-1),g);
  dumpS(dir+"/w"+to_string(k),w);
  printf("%d: depth %lld block 2^%d, word %lld letters in %zu runs, memo %zu (+%zu), %.1fs\n",k,depth,S,lenS(w),runsS(w),rs.size(),total,(double)(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);
  if(!lenS(w)){printf("EMPTY: every letter has been processed; steps in the cascade %s\n",dec(tot).c_str());return 0;}
  in=w;g=gc;gc.clear();sz=S;inh=st==HLT;have=true;w=o;depth+=1ll<<S;k++;}
}
static const ll INF=4e18;
struct EK{u32 n;int t;ll p;G g;bool operator==(const EK&o)const{return n==o.n&&t==o.t&&p==o.p&&g==o.g;}};
struct EH{size_t operator()(const EK&a)const{u64 h=mix(((u64)a.n<<8)|a.t)+a.p;for(ll x:a.g)h=mix(h*3+x);return mix(h);}};
unordered_map<EK,u128,EH> em;
static u128 E(u32 n,int t,const G&g,ll p);
// steps in block b, fed with u, until it sends out its p-th letter (p=INF: until it halts); q: how many letters of u have come in by then
static u128 EW(u32 b,const Wd&u,G g,ll p,ll&q,bool&hit){u128 tot=0;q=0;hit=false;
 for(auto&[t,n]:u){ll rem=n;int L=t>=X?4:1;while(rem){bool done=false;
   for(int j=63-__builtin_clzll(rem);j>=0;j--){Res r=Fn(b,t,j);if(r.st!=OK)continue;ll k=nE(*wl[r.w]),l=len(*wl[r.w]);if(l>=p||(g.size()&&k>g[0]))continue;
     b=r.n;tot+=r.c;g=shft(g,k);if(p<INF)p-=l;rem-=1ll<<j;q+=(1ll<<j)*L;done=true;break;}
   if(done)continue;
   int y[4],m=letters(t,y);for(int i=0;i<m;i++){Res r=FG(b,y[i],g);ll l=len(*wl[r.w]);q++;
     if(r.st==BAD){puts("BAD in EW");exit(1);}
     if(r.st==HLT||l>=p){hit=true;return tot+E(b,y[i],g,(r.st==HLT&&l<p)?INF:p);}
     b=r.n;tot+=r.c;g=shft(g,nE(*wl[r.w]));if(p<INF)p-=l;}
   rem--;}}
 return tot;}
static u128 E(u32 n,int t,const G&g,ll p){
 if(!lv[n])return p==INF?1:p;
 EK key{n,t,p,g};auto it=em.find(key);if(it!=em.end())return it->second;
 u32 a=nd[n]>>32,b=(u32)nd[n];G ig;Res x;
 for(;;){x=FG(a,t,ig);if(x.st==BAD){puts("BAD in E");exit(1);}u32 b2=b;Wd o;ll pos=-1;int s=feedg(b2,*wl[x.w],o,g,&pos);if(s==BAD){flip(ig,pos);continue;}break;}
 ll q;bool hit;u128 sb=EW(b,*wl[x.w],g,p,q,hit);
 if(!hit&&!(p==INF&&x.st==HLT)){puts("no hit in E");exit(1);}
 u128 r=sb+E(a,t,ig,hit?q:INF);em[key]=r;return r;}
static u32 zero(int S){u32 b=0;for(int i=0;i<S;i++)b=mk(b,b);return b;}
// back from the halting block to block 0 (and the blocks after it): exact.  DIR and LOG as written by run
static int exact(const string&dir,const char*log){map<int,int> S;int H=-1;{ifstream f(log);string l;bool hl=false;while(getline(f,l)){int k,s;ll d;if(l[0]=='H')hl=true;else if(sscanf(l.c_str(),"%d: depth %lld block 2^%d",&k,&d,&s)==3){S[k]=s;if(hl){H=k;hl=false;}}}}
 int last=S.rbegin()->first;u128 tot=0;ll p=INF;
 for(int k=last-1;k>=0;k--){if(rs.size()>15000000){reset();em.clear();}
  Wd w=parse((dir+"/w"+to_string(k)).c_str());G g;{ifstream f(dir+"/g"+to_string(k));ll x;while(f>>x)g.push_back(x);}
  ll q;bool h;u128 s=EW(zero(S[k]),w,g,k>H?INF:p,q,h);tot+=s;
  if(k>H?h:!h){printf("block %d: unexpected\n",k);return 1;}
  if(k<=H)p=q;if(k>=H-2||k%20==0)printf("block %d: %s steps, letters in %lld of %lld\n",k,dec(s).c_str(),q,len(w)),fflush(stdout);}
 printf("letters of w0 used: %lld; steps in the cascade up to the halt: %s\n",p,dec(tot).c_str()); return 0;}
static int probe(int c,char**v){Wd w=parse(v[2]);int S=atoi(v[3]);G g;ifstream f(v[4]);ll x;while(f>>x)g.push_back(x);for(int i=5;i<c;i++){ll q;bool h;u128 s=EW(zero(S),w,g,atoll(v[i]),q,h);printf("%s: %s steps, letter %lld%s\n",v[i],dec(s).c_str(),q,h?"":" (not reached)");}return 0;}
// the first L letters that the right part sends out (the kind of an E: does the cell left of the start hold 1?), and its steps
static int word(int L){static const char*T="1RB0LA0LC0RA1LA1LD1LC0LE1RF0LF0RB---";const int CUT=3000;vector<char> s(100000,0),l(CUT+2,0);ll p=0,st=0;int q=0,n=0;string o;
 while(n<L){const char*t=T+6*q+3*s[p];s[p]=t[0]=='1';q=t[2]-'A';st++;if(t[1]=='R'){p++;continue;}if(p>0){p--;continue;}
  n++;char a='A'+q;o+=a=='E'&&l[0]?'e':a;q=a=='A'?1:a=='C'?0:a=='E'&&!l[0]?5:1; // the state in which the head comes back
  vector<pair<int,char>> k{{0,a}};while(k.size()){auto [i,x]=k.back();k.pop_back();if(i>=CUT)continue;char&z=l[i];const char*r="";
   if(!z){if(x=='C')r="A";else if(x=='D')r="CAC";if(x=='A'||x=='D'||x=='E')z=1;}
   else if(x=='A')r="AC";else if(x=='C'){z=0;r="D";}else if(x=='E')r="FC";else if(x=='D'){if(l[i+1])r="EC";else{z=0;r="E";}}
   for(int j=strlen(r)-1;j>=0;j--)k.push_back({i+1,r[j]});}}
 for(char a:o)printf("%c1 ",a);puts("");fprintf(stderr,"%lld steps in the right part\n",st);return 0;}
int main(int c,char**v){V=5;wid({});string m=c>1?v[1]:"";
 if(m=="word"&&c==3)return word(atoi(v[2]));if(m=="run"&&c>=8)return run(c-1,v+1);if(m=="exact"&&c==4)return exact(v[2],v[3]);if(m=="probe"&&c>=6)return probe(c,v);
 puts("usage: see the top of cascade.cpp");return 1;}
