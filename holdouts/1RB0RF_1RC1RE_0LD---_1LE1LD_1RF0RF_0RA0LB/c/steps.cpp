// The exact halting step (README.md, "The halting step"): the forward pass of linear.cpp, then a backward pass that finds
// how many tokens each level has received when the machine halts.
// usage: g++ -O3 -march=native -std=c++20 -o steps steps.cpp && ./steps 27      # 4 seconds, 2 GB
//        ./steps 14 LEVEL    # the same count for the first level >= LEVEL that starts with a single 0 (py/steps.py compares)
#include <bits/stdc++.h>
#include <cassert>
using namespace std;typedef uint64_t u64;typedef long long ll;typedef vector<u64> V;
struct Halt{};
static string st(string s){while(!s.empty()&&s.back()=='D')s.pop_back();return s;}
static string S(const string&y);
static string act(string s,string ops){string out;
  while(!ops.empty()){
    if(s.empty()||s[0]=='D'){string r=s.empty()?"":s.substr(1);size_t n=0;while(n<ops.size()&&ops[n]=='e')n++;
      string y=n?act(r,string(n,'a')):r; if(n==ops.size())return out+st("D"+y);
      s=S(y);ops=ops.substr(n+1);if(ops.empty())return out+s;continue;}
    char c=s[0];string o;for(char x:ops){if(x=='a'){if(c=='0'){c='1';o+="ae";}else c='0';}else o+=c=='0'?'a':'e';}
    out+=c;s=s.substr(1);ops=o;}
  return out+s;}
static string T(const string&y){if(y.empty())return "0";if(y[0]=='0')return "1"+st("D"+y.substr(1));if(y[0]=='1')return "1"+T(y.substr(1));return "0"+y.substr(1);}
static string S(const string&y){if(y.empty())return "1";if(y[0]=='D')throw Halt();if(y[0]=='0')return "1"+T(act(y.substr(1),"e"));
  string z=y.substr(1);if(z.empty()||z[0]=='D')return "11"+act(z.empty()?z:z.substr(1),"ae");if(z[0]=='1')return "10"+T(z.substr(1));return "10"+st("D"+z.substr(1));}
struct Tr{int to=-2;string pre;};
vector<string> nm;unordered_map<string,int> id;vector<array<Tr,64>> tr;
int gid(const string&s){auto it=id.find(s);if(it!=id.end())return it->second;int k=nm.size();id[s]=k;nm.push_back(s);tr.emplace_back();return k;}
int cur;string pend;size_t pp=0;ll level=0;int trace=0;size_t maxX=0;
static void strip(string x,string&pre){size_t i=0;while(i<x.size()&&x[i]!='D')i++;pre=x.substr(0,i);cur=gid(st(x.substr(i)));}
const int LW=24,PAD=128;typedef array<u64,LW> P;
struct Tf{ll d=0,m=0;V C;};
struct Node{ll d=0,m=0,L0=0,L1=0,R=0;V C;Node*a=nullptr,*b=nullptr;};
vector<unsigned char> kind;ll Hstop=-1,Dsum=0;bool done=false;u64 lastW;ll lastL;
static const char*TB[6]={"1RB0RF","1RC1RE","0LD---","1LE1LD","1RF0RF","0RA0LB"};
static ll rt(string&t,char&q){int p=0;ll n=0;while(p>=0){if(p>=(int)t.size())t+='0';const char*r=TB[q-'A']+3*(t[p]-'0');t[p]=r[0];p+=r[1]=='R'?1:-1;q=r[2];n++;}return n;}
static map<pair<string,int>,pair<ll,ll>> cm;
static pair<ll,ll> cst(const string&X,int i,bool a){auto&e=cm[{X,a?i:-1-i}];if(e.first+e.second)return e;string t;for(char c:X)t+=c=='D'?"0":c=='0'?"10":"11";ll n=0;char q;
  for(int k=0;k<i;k++){q='F';n+=rt(t,q);assert(q=='E');q='F';n+=rt(t,q);assert(q=='B');q='C';n+=rt(t,q);assert(q=='D');}
  ll ce=n,ca=0;if(a){q='A';ca=rt(t,q);assert(q=='D');}return e={ce,ca};}
static void sx(u64*a,ll na,const u64*b,ll nb,ll s){ // a ^= b << s  (words)
  ll w=s>>6;int r=s&63;
  if(!r){ll e=min(nb,na-w);for(ll i=0;i<e;i++)a[i+w]^=b[i];return;}
  ll e=min(nb,na-w-1);for(ll i=0;i<e;i++){a[i+w]^=b[i]<<r;a[i+w+1]^=b[i]>>(64-r);}
  if(e<nb&&e>=0&&e+w<na)a[e+w]^=b[e]<<r;}
static void mulp(V&v,ll bits,ll M){ // v *= (1+x)^M mod x^bits
  ll n=(bits+63)>>6;v.resize(n,0);
  for(ll s=1;s<bits&&s<=M;s<<=1)if(M&s){ll w=s>>6;int r=s&63;
    for(ll i=n-1;i>=w;i--){u64 t=v[i-w]<<r;if(r&&i-w-1>=0)t|=v[i-w-1]>>(64-r);v[i]^=t;}}
  if(bits&63)v[n-1]&=(1ull<<(bits&63))-1;}
static void leaf(u64 W,Tf&t){lastW=W;lastL=level;int known=64;ll d=0,m=0;P C{},Q{};Q[PAD/64]=1; // Q = x^(d+PAD)(1+x)^m
  auto shr=[&]{for(int i=0;i<LW-1;i++)Q[i]=Q[i]>>1|Q[i+1]<<63;Q[LW-1]>>=1;};
  auto shl=[&](int k){while(k>0){int q=min(k,63);for(int i=LW-1;i>0;i--)Q[i]=Q[i]<<q|Q[i-1]>>(64-q);Q[0]<<=q;k-=q;}};
  while(known>40||d<=0){
    if(pp<pend.size()){int c=pend[pp++]=='0';if(c){shr();for(int i=0;i<LW;i++)C[i]^=Q[i];d--;}m++;
      for(int i=LW-1;i>0;i--)Q[i]^=Q[i]<<1|Q[i-1]>>63;Q[0]^=Q[0]<<1;
      // division by 1+x is a prefix xor; bits past 64 are dropped
      u64 z=c?W<<1|1:W;z^=z<<1;z^=z<<2;z^=z<<4;z^=z<<8;z^=z<<16;z^=z<<32;W=z;if(c&&known<64)known++;
      kind.push_back(c?0:1);level++;
      if(d<-(PAD-8)||m+d>64*LW-PAD-80){fprintf(stderr,"leaf range d %lld m %lld\n",d,m);exit(3);}
    }else{
      int i=W?__builtin_ctzll(W):64;if(i>=known){fprintf(stderr,"leaf: %d leading e at level %lld\n",i,level);exit(3);}
      if(Hstop>=0&&level>=Hstop){done=true;Dsum+=cst(nm[cur],i,false).first+i;kind.push_back(2+i);return;}
      if(trace)printf("%lld %s %d\n",level,nm[cur].c_str(),i);
      Tr&r=tr[cur][i];
      if(r.to==-2){string p;int c0=cur;string y=nm[cur].empty()?"":nm[cur].substr(1);
        try{string s=S(act(y,string(i,'a')));maxX=max(maxX,s.size());strip(s,p);tr[c0][i].to=cur;tr[c0][i].pre=p;cur=c0;}
        catch(Halt&){printf("HALT at level %lld, X = %s, i = %d\n",level,nm[c0].c_str(),i);done=true;cur=c0;Dsum+=cst(nm[c0],i,false).first+i;kind.push_back(2+i);return;}}
      Tr&q=tr[cur][i];{auto z=cst(nm[cur],i,true);Dsum+=z.first+z.second+i+1;}kind.push_back(2+i);pend=q.pre;pp=0;cur=q.to;level++;
      // add x^i in W's frame, then divide by x^(i+1)
      shl(i);for(int j=0;j<LW;j++)C[j]^=Q[j];shl(1);d+=i+1;
      W=i==63?0:W>>(i+1);known-=i+1;
    }
    if(known<64)W&=(1ull<<known)-1;
  }
  t.d=d;t.m=m;for(int i=0;i<PAD/64;i++)if(C[i]){fprintf(stderr,"neg part\n");exit(3);}
  t.C.assign(C.begin()+PAD/64,C.end());while(!t.C.empty()&&!t.C.back())t.C.pop_back();}
static void apply(V&W,ll n,const Tf&t){ // W known mod x^n -> known mod x^(n-d)
  ll nw=(n+63)>>6;W.resize(nw,0);sx(W.data(),nw,t.C.data(),min<ll>(t.C.size(),nw),0);
  ll K=1;while(K<n)K<<=1;ll M=(K-t.m%K)%K;mulp(W,n,M);
  ll w=t.d>>6;int r=t.d&63;ll nn=(n-t.d+63)>>6;
  for(ll i=0;i<nn;i++){u64 z=i+w<nw?W[i+w]>>r:0;if(r&&i+w+1<nw)z|=W[i+w+1]<<(64-r);W[i]=z;}
  W.resize(nn);}

static Node* go(V&W,ll n){ // returns the tree of the finished leaves (null if none)
  if(n==64){Node*N=new Node;Tf t;N->L0=level;leaf(W[0],t);if(done){delete N;return nullptr;}N->L1=level;N->d=t.d;N->m=t.m;N->C=t.C;N->R=N->L1-N->L0+8;return N;}
  ll h=n/2;V L(W.begin(),W.begin()+h/64);Node*a=go(L,h);V().swap(L);if(done)return a;
  Tf ta;ta.d=a->d;ta.m=a->m;ta.C=a->C;apply(W,n,ta);W.resize(h/64,0);Node*b=go(W,h);if(!b)return a;
  Node*N=new Node;N->a=a;N->b=b;N->L0=a->L0;N->L1=b->L1;N->R=a->R+b->R;N->d=a->d+b->d;N->m=a->m+b->m;
  V bc=b->C;ll bits=(ll)bc.size()*64+a->m+1;mulp(bc,bits,a->m);ll tw=max<ll>(a->C.size(),(bits+a->d+63)/64+1);N->C=a->C;N->C.resize(tw,0);sx(N->C.data(),tw,bc.data(),bc.size(),a->d);
  while(!N->C.empty()&&!N->C.back())N->C.pop_back();return N;}
struct Win{ll lo,hi;V v;}; // bits lo..hi-1
static bool gb(const Win&w,ll t){if(t<0)return 0;if(t<w.lo||t>=w.hi){fprintf(stderr,"window\n");exit(4);}ll p=t-w.lo;return w.v[p>>6]>>(p&63)&1;}
static u64 word(const V&v,ll nb,ll p){ // 64 bits at position p, zero outside
  if(p<=-64||p>=nb)return 0;if(p<0)return word(v,nb,0)<<(-p);ll w=p>>6;int r=p&63;u64 z=v[w]>>r;if(r&&w+1<(ll)v.size())z|=v[w+1]<<(64-r);return z;}
static Win cut(const Win&w,ll lo,ll hi){if((lo<w.lo&&w.lo>0)||hi>w.hi){fprintf(stderr,"cut %lld %lld of %lld %lld\n",lo,hi,w.lo,w.hi);exit(4);}Win r;r.lo=lo;r.hi=hi;r.v.resize((hi-lo+63)/64);for(size_t i=0;i<r.v.size();i++)r.v[i]=word(w.v,w.v.size()*64,lo-w.lo+64*(ll)i);
  if((hi-lo)&63)r.v.back()&=(1ull<<((hi-lo)&63))-1;return r;}
static ll n_;static bool wn;static __int128 Sum=0;static ll maxn=0;
static inline void lev(int c,bool wt1,bool wt0){ // wt0 = W[idx], wt1 = W[idx-1]
  ll idx=n_+c,t;int s;bool w;if(wn){t=idx;s=0;w=wt0;}else{t=idx-1;w=wt1;s=w?0:1;}
  int P,cx=0;if(s==0){if(!w){P=3;if(!wn)abort();}else if(wn)P=2;else{P=8;cx=1;}}else P=6;
  Sum+=8*(__int128)t-cx+2*(s-c)+P;n_=t;wn=w;}
static void back(const Node*N,const Win&E){
  if(!N->a){Win w=cut(E,n_-N->R,n_+N->R);ll sz=w.v.size();u64*v=w.v.data();ll lo=w.lo;
    for(ll L=N->L1-1;L>=N->L0;L--){int k=kind[L];
      if(k==0){for(ll i=0;i<sz;i++)v[i]^=v[i]>>1|(i+1<sz?v[i+1]<<63:0);if(lo<0){ll p=-1-lo;if(p<sz*64)v[p>>6]&=~(1ull<<(p&63));}}
      else if(k==1){for(ll i=sz-1;i>=0;i--)v[i]^=v[i]<<1|(i?v[i-1]>>63:0);}
      else{int i=k-2;lo+=i+1;n_+=i+1;if(lo<=i){ll p=i-lo;if(p<sz*64)v[p>>6]|=1ull<<(p&63);}continue;}
      auto g=[&](ll t){if(t<0)return false;ll p=t-lo;return bool(v[p>>6]>>(p&63)&1);};
      lev(k,g(n_+k-1),g(n_+k));if(g(n_)!=wn)abort();}
    return;}
  back(N->b,cut(E,n_-N->b->R,n_+N->b->R));
  const Node*b=N->b;ll lo=n_-N->a->R,hi=n_+N->a->R;Win U=cut(E,lo-b->d-b->m,hi-b->d);mulp(U.v,U.hi-U.lo,b->m);
  Win w;w.lo=lo;w.hi=hi;w.v.resize((hi-lo+63)/64);for(size_t i=0;i<w.v.size();i++)w.v[i]=word(U.v,U.v.size()*64,b->m+64*(ll)i)^word(b->C,b->C.size()*64,lo+64*(ll)i);
  U.v.clear();U.v.shrink_to_fit();
  // letters before the first one are zero
  if(lo<0){ll q=min(-lo,hi-lo);for(ll i=0;i<(q>>6);i++)w.v[i]=0;if(q&63)w.v[q>>6]&=~((1ull<<(q&63))-1);}
  back(N->a,w);}
int main(int c,char**v){int k=atoi(v[1]);if(c>2)Hstop=atoll(v[2]);gid("");string p;strip("0",p);pend=p;pp=0;ll n=1ll<<k;Node*R;{V W(n/64,0);R=go(W,n);}
  if(!done){puts("not reached");return 1;}
  ll H=level;printf("level %lld, last leaf from %lld, i = %d\n",H,lastL,kind[H]-2);
  // last, unfinished leaf: its words are followed forward from its first 64 letters
  vector<array<bool,200>> ws;{array<bool,200> x{};for(int i=0;i<64;i++)x[i]=lastW>>i&1;for(ll L=lastL;L<H;L++){ws.push_back(x);int q=kind[L];array<bool,200> y{};if(q<2){bool s=q;if(q==0){for(int t=0;t<199;t++){y[t]=!s;s^=x[t];}}else{s=false;for(int t=0;t<199;t++){s^=x[t];y[t]=s;}}}else for(int t=0;t+q-1<200;t++)y[t]=x[t+q-1];x=y;}
   n_=kind[H]-2;wn=1;if(!x[n_])abort();}
  for(ll L=H-1;L>=lastL;L--){int q=kind[L];if(q>=2){n_+=q-1;continue;}auto&x=ws[L-lastL];lev(q,n_+q?x[n_+q-1]:0,x[n_+q]);if(n_>60||x[n_]!=wn)abort();}
  {ll np=0;for(ll i=0;i<H;i++)np+=kind[i]<2;printf("position %lld\n",1+2*np);}
  printf("tokens at the last leaf %lld\n",n_);
  if(R){Tf t;t.d=R->d;t.m=R->m;t.C=R->C;ll nb=max(n,(ll)4*(R->R+R->d+R->m)+4096);nb=(nb+63)/64*64;V W(nb/64,0);apply(W,nb,t);Win E;E.lo=0;E.hi=nb-t.d;E.v.swap(W);
    back(R,cut(E,n_-R->R,n_+R->R));}
  if(wn)abort();
  __int128 N=n_,Tt=13+18*N+4*N*(N-1)+1+Sum+Dsum;printf("tokens at the top %lld\nsteps before the last token %lld\nhalting step (if this is the halt) %lld\n",n_,(ll)Tt,(ll)(Tt+3));}
