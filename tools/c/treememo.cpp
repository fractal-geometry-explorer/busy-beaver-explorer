// treememo: exact accelerated simulator for a 2-symbol Turing machine from blank tape.
// The tape is cut into blocks of B cells, and the blocks are the leaves of a binary tree. run(node, side, state) follows the head
// from the edge of a node until it leaves the node again (or halts, or meets a sentinel just outside the visited cells) and is memoized.
// The tree is not balanced: block borders that the head crosses often are put deep in the tree, rarely crossed ones near the root
// (crossing counts are measured on the run itself), so that counters nested in counters are crossed one digit per level.
// usage: treememo MACHINE PRE EVENTS [CAP] [MEMOCAP]
// prints a line for every new leftmost (L) or rightmost (R) cell: step, state, side, extent, memo size, work, tape ('>' before the head cell)
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u128; typedef uint32_t u32; typedef uint64_t u64; typedef long double ld;
#ifndef B
#define B 4
#endif
struct Big{u128 v=0;ld d=0;void add(const Big&o){d+=o.d;v=d<1e38L?v+o.v:0;}}; // exact below 10^38, rounded beyond
static string ps(const Big&b){char q[40];if(b.d>=1e38L){snprintf(q,40,"~%.8Lg",b.d);return q;}u128 v=b.v;if(!v)return "0";string s;while(v){s+=char('0'+(int)(v%10));v/=10;}reverse(s.begin(),s.end());return s;}
static u64 mix(u64 x){x^=x>>31;x*=0x7fb5d329728ea185ULL;x^=x>>27;x*=0x81dadef4bc2dd44dULL;x^=x>>33;return x;}
struct UH{size_t operator()(u64 x)const{return mix(x);}};
int T[6][2],P3; struct Node{u32 l,r;int len;}; vector<Node> nd; unordered_map<u64,u32,UH> nh;
struct Res{u32 n;signed char ex,s;short pos;u32 c;Big t;}; // ex: 0 left 1 right 2 sentinel 3 halt; pos: cell from the node's left edge; c: counts
unordered_map<u64,Res,UH> memo; vector<float> pool; vector<Res> bt; u64 iters=0,cap; struct Cap{}; vector<double> g;
void bget(int v,char*c){for(int i=B-1;i>=0;i--){c[i]=v%3;v/=3;}}
int bid(const char*c){int v=0;for(int i=0;i<B;i++)v=v*3+c[i];return v;}
Res bsim(int w,int h,int s){char c[B];bget(w,c);Res r;r.c=0;r.pos=0;int t=0;
 while(1){if(h<0){r.ex=0;break;}if(h>=B){r.ex=1;break;}if(c[h]==2){r.ex=2;r.pos=h;break;}int a=T[s][(int)c[h]];if(a<0){r.ex=3;r.pos=h;break;}c[h]=a&1;h+=(a&2)-1;s=a>>3;t++;}
 r.n=bid(c);r.s=s;r.t.v=t;r.t.d=t;return r;}
u32 mk(u32 l,u32 r){u64 k=((u64)l<<32)|r;auto it=nh.find(k);if(it!=nh.end())return it->second;u32 id=nd.size();nd.push_back({l,r,nd[l].len+nd[r].len});nh[k]=id;return id;}
Res run(u32 n,int side,int s,int off);
// continue in node (l,r) with the head just entering child `at` from `side`
Res loop(u32 l,u32 r,int at,int side,int s,int off,vector<float>&c,Big t){
 int ll=nd[l].len,rl=nd[r].len;Res R;R.t=t;
 try{while(1){if(++iters>cap)throw Cap();
  Res q=at?run(r,side,s,off+ll):run(l,side,s,off);s=q.s;R.t.add(q.t);
  int cl=at?rl:ll;float*d=&c[at?ll:0];if(cl>1){const float*p=&pool[q.c];for(int i=0;i<cl-1;i++)d[i]+=p[i];}
  (at?r:l)=q.n;
  if(q.ex>=2){R.ex=q.ex;R.pos=q.pos+(at?ll*B:0);break;}
  if(q.ex==at){R.ex=at;break;}
  c[ll-1]++;side=at?1:0;at=1-at;}}
 catch(Cap&){for(size_t i=0;i<c.size();i++)g[off+i]+=c[i];throw;}
 R.n=mk(l,r);R.s=s;return R;}
Res run(u32 n,int side,int s,int off){
 if(n<(u32)P3)return bt[(n*6+s)*2+side];
 u64 key=((u64)n<<4)|(s*2+side);auto it=memo.find(key);if(it!=memo.end())return it->second;
 vector<float> c(nd[n].len-1,0.f);Res R=loop(nd[n].l,nd[n].r,side,side,s,off,c,Big());
 R.c=pool.size();pool.insert(pool.end(),c.begin(),c.end());memo[key]=R;return R;}
// head at cell h of node n (not memoized)
Res from(u32 n,int h,int s,int off){
 if(n<(u32)P3)return bsim(n,h,s);
 u32 l=nd[n].l,r=nd[n].r;int ll=nd[l].len;int at=h>=ll*B;Res q=at?from(r,h-ll*B,s,off+ll):from(l,h,s,off);(at?r:l)=q.n;
 if(q.ex>=2){Res R=q;R.n=mk(l,r);if(at)R.pos+=ll*B;return R;}
 if(q.ex==at){Res R=q;R.n=mk(l,r);return R;}
 vector<float> c(nd[n].len-1,0.f);c[ll-1]=1;Res R=loop(l,r,1-at,at?1:0,q.s,off,c,q.t);
 for(size_t i=0;i<c.size();i++)g[off+i]+=c[i];return R;}
u32 build(const vector<int>&bl,const vector<int>&w,int i,int j){if(j-i==1)return bl[i];int best=-1;double bv=1e99;double mid=(i+j)/2.0-1;
 for(int k=i;k<j-1;k++){double v=w[k]*1e6+fabs(k-mid);if(v<bv){bv=v;best=k;}}return mk(build(bl,w,i,best+1),build(bl,w,best+1,j));}
void leaves(u32 n,char*p){if(n<(u32)P3){bget(n,p);return;}leaves(nd[n].l,p);leaves(nd[n].r,p+nd[nd[n].l].len*B);}
int main(int c,char**v){const char*m=v[1];long pre=atof(v[2]);long maxev=atof(v[3]);u64 cap0=c>4?atof(v[4]):2e5;size_t mc=c>5?atof(v[5]):4e6;
 for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=m+s*7+b*3;T[s][b]=p[0]=='-'?-1:(p[0]-'0')|((p[1]=='R')<<1)|((p[2]-'A')<<3);}
 P3=1;for(int i=0;i<B;i++)P3*=3;bt.resize(P3*12);for(int w=0;w<P3;w++){nd.push_back({0,0,1});for(int s=0;s<6;s++)for(int d=0;d<2;d++)bt[(w*6+s)*2+d]=bsim(w,d?B-1:0,s);}
 const int N=1<<15,NB=N/B;vector<char> t(N,0);int O=N/2,h=O,s=0,lo=h,hi=h;Big S;Big one;one.v=1;one.d=1;vector<double> G(NB,0);
 auto plain=[&](long n,bool sent)->int{for(long k=0;k<n;k++){if(t[h]==2)return 1;int a=T[s][(int)t[h]];if(a<0)return 2;t[h]=a&1;int o=h/B;h+=(a&2)-1;if(h/B!=o)G[min(o,h/B)]++;s=a>>3;S.add(one);if(!sent){lo=min(lo,h);hi=max(hi,h);}}return 0;};
 if(plain(pre,false)==2){printf("HALT %s\n",ps(S).c_str());return 0;}
 u64 tot=0;
 for(long ev=0;ev<maxev;){
  t[lo-1]=2;t[hi+1]=2;int st=0;u64 it0=tot;
  for(cap=cap0;!st;){ int b0=(lo-1)/B,b1=(hi+1)/B+1;vector<int> bl,w;for(int b=b0;b<b1;b++){bl.push_back(bid(&t[b*B]));w.push_back((int)floor(2*log2(G[b]+1e-30)));}
   if(memo.size()>mc||pool.size()>3e8){memo.clear();nh.clear();pool.clear();nd.resize(P3);}
   u32 n=build(bl,w,0,bl.size());g.assign(bl.size(),0);iters=0;
   try{Res r=from(n,h-b0*B,s,0);leaves(r.n,&t[b0*B]);S.add(r.t);s=r.s;h=b0*B+r.pos;st=r.ex==3?2:1;}catch(Cap&){cap+=cap/2;}
   tot+=iters;double mx=0;for(double x:g)mx=max(mx,x);double mG=0;for(double x:G)mG=max(mG,x);
   // old counts keep a fifth of the weight of the new ones
   if(mx>0)for(size_t i=0;i<g.size();i++)G[b0+i]=g[i]/mx+(mG>0?0.2*G[b0+i]/mG:0);
  }
  t[lo-1]=0;t[hi+1]=0;ev++;bool left=h<lo;if(st!=2){if(left)lo=h;else hi=h;}
  printf("%s %.5Lg %c %s lo=%d hi=%d memo=%zu it=%.3g ",ps(S).c_str(),S.d,'A'+s,st==2?"HALT":left?"L":"R",lo-O,hi-O,memo.size(),(double)(tot-it0));
  for(int i=lo;i<=hi;i++){if(i==h)putchar('>');putchar('0'+t[i]);}puts("");fflush(stdout);
  if(st==2)break;if(lo<100||hi>N-100){puts("width");break;}
 }}
