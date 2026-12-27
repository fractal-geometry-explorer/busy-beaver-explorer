// As allcuts.cpp, but every signal to the right also tells how many visited cells lie left of the cut (at most D). usage: allcuts_dist MACHINE N K D MAXSTATES
#include <bits/stdc++.h>
using namespace std; typedef uint64_t U; typedef uint32_t u; typedef uint16_t s16;
int N,K,D; size_t MX; int wr_[6][2],mv[6][2],nx[6][2];
struct St{ u c,l,r; unsigned char side,vis; bool operator==(const St&o)const{return c==o.c&&l==o.l&&r==o.r&&side==o.side&&vis==o.vis;} }; struct H{size_t operator()(const St&s)const{U h=s.c*0x9E3779B97F4A7C15ull^s.l; h=h*0x9E3779B97F4A7C15ull^s.r; h=h*0x9E3779B97F4A7C15ull^(s.side<<5|s.vis); return h^h>>29;}};
vector<U> win; unordered_map<U,u> wi; vector<vector<s16>> nextSig; vector<vector<u>> wait_; vector<St> S; unordered_map<St,u,H> id;
static u wid(U w){ auto r=wi.emplace(w,(u)win.size()); if(r.second){win.push_back(w);nextSig.emplace_back();wait_.emplace_back();} return r.first->second; }
static int dist(u w){return win[w]>>56;}
static u app(u i,int s){ U w=(win[i]&((1ull<<56)-1))<<4|(s&15); w&=(1ull<<4*K)-1; return wid(w|(U)(s>>4)<<56); }
deque<u> Q; deque<pair<u,int>> E; bool stop=0;
static void addst(const St&k){ auto r=id.emplace(k,(u)S.size()); if(r.second){S.push_back(k);Q.push_back(r.first->second);} }
static void addnext(u w,int s){ auto&v=nextSig[w]; if(find(v.begin(),v.end(),(s16)s)!=v.end())return; v.push_back(s); for(u k:wait_[w])E.push_back({k,s}); }
static void runin(St x,int p,int q){ long st=0; while(p>=0&&p<N){ if(!win[x.l]&&N-p>x.vis)x.vis=N-p; int b=x.c>>p&1; if(nx[q][b]<0){stop=1;return;} x.c=(x.c&~(1u<<p))|(u)wr_[q][b]<<p; p+=mv[q][b]; q=nx[q][b]; if(++st>1000000)return; }
 if(p<0){int s=(q+1)|dist(x.l)<<4; addnext(x.l,s); x.l=app(x.l,s); x.vis=N; x.side=1;} else { int d=win[x.l]?min(D,dist(x.l)+N):min(D,(int)x.vis); int s=(q+1)|8|d<<4; addnext(x.r,s); x.r=app(x.r,s); x.side=2;} addst(x); }
static void enter(u k,int s){ St x=S[k]; if(s&8){ x.l=app(x.l,s); x.vis=N; runin(x,0,(s&7)-1);} else { x.r=app(x.r,s); runin(x,N-1,(s&7)-1);} }
int main(int c,char**a){ N=atoi(a[2]);K=atoi(a[3]);D=atoi(a[4]);MX=atol(a[5]); for(int q=0;q<6;q++)for(int b=0;b<2;b++){ const char*t=a[1]+q*7+b*3; if(t[0]=='-'){nx[q][b]=-1;continue;} wr_[q][b]=t[0]-'0'; mv[q][b]=t[1]=='R'?1:-1; nx[q][b]=t[2]-'A'; }
 u e=wid(0); St z{0,e,e,0,0}; addst(z); for(int p=0;p<N&&!stop;p++)runin(z,p,0);
 while((Q.size()||E.size())&&!stop&&S.size()<MX){ if(E.size()){ auto x=E.front(); E.pop_front(); enter(x.first,x.second); continue; }
  u k=Q.front(); Q.pop_front(); St x=S[k]; if(x.side!=2){ wait_[x.l].push_back(k); auto v=nextSig[x.l]; for(int s:v)if(s&8)enter(k,s); } if(x.side!=1){ if(!(x.side==0&&x.l==x.r))wait_[x.r].push_back(k); auto v=nextSig[x.r]; for(int s:v)if(!(s&8))enter(k,s); } }
 long nn=0; for(auto&v:nextSig)nn+=v.size(); printf("N=%d K=%d D=%d %s states %zu windows %zu signals %ld\n",N,K,D,stop?"HALT":(Q.empty()&&E.empty())?"CLOSED":"BIG",S.size(),win.size(),nn); }
