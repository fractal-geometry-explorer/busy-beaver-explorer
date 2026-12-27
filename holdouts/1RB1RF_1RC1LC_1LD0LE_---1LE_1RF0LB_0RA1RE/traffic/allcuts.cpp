// Closure over all cuts of the tape at once. A signal is the state in which the head crosses a cut, with its direction. For a cut, keep the last K signals.
// NEXT maps such a window to the signals that may follow. A block of N cells rests with its cells, the windows of its two cuts, and the side the head is on.
// It may be entered with any signal NEXT allows; what it sends out is added to NEXT. Least fixed point; if no block halts, the machine never halts from blank tape.
// (Induction on time: each cut is the left cut of one block and the right cut of another, so each new signal was produced by a block that is in the list.)
// usage: allcuts MACHINE N K MAXSTATES
#include <bits/stdc++.h>
using namespace std; typedef uint64_t U; typedef uint32_t u;
int N,K; size_t MX; int wr_[6][2],mv[6][2],nx[6][2];
vector<U> win; unordered_map<U,u> wi; vector<u> nextSig; vector<vector<U>> wait_; // window: signals of 4 bits (state+1 | dir<<3), latest lowest; length implicit
static u wid(U w){ auto r=wi.emplace(w,(u)win.size()); if(r.second){win.push_back(w);nextSig.push_back(0);wait_.emplace_back();} return r.first->second; }
static u app(u id,int s){ U w=win[id]<<4|s; if(K<16)w&=(1ull<<4*K)-1; return wid(w); }
unordered_set<U> seen; deque<U> Q; deque<pair<U,int>> E; long halts=0; bool stop=0;
static U key(u c,u l,u r,int side){return (U)c|(U)l<<14|(U)r<<38|(U)side<<62;}
static void addst(U k){ if(seen.insert(k).second)Q.push_back(k); }
static void addnext(u w,int s){ if(nextSig[w]>>s&1)return; nextSig[w]|=1u<<s; for(U k:wait_[w])E.push_back({k,s}); }
static void runin(u c,u l,u r,int p,int q){ long st=0; while(p>=0&&p<N){ int b=c>>p&1; if(nx[q][b]<0){halts++;stop=1;return;} c=(c&~(1u<<p))|(u)wr_[q][b]<<p; p+=mv[q][b]; q=nx[q][b]; if(++st>1000000)return; }
 if(p<0){int s=q+1; addnext(l,s); l=app(l,s); addst(key(c,l,r,1));} else {int s=(q+1)|8; addnext(r,s); r=app(r,s); addst(key(c,l,r,2));} }
int main(int c,char**a){ string m=a[1]; N=atoi(a[2]);K=atoi(a[3]);MX=atol(a[4]); for(int q=0;q<6;q++)for(int b=0;b<2;b++){ const char*t=a[1]+q*7+b*3; if(t[0]=='-'){nx[q][b]=-1;continue;} wr_[q][b]=t[0]-'0'; mv[q][b]=t[1]=='R'?1:-1; nx[q][b]=t[2]-'A'; }
 u e=wid(0); addst(key(0,e,e,0)); for(int p=0;p<N&&!stop;p++)runin(0,e,e,p,0);
 // signals moving right enter over the left cut (bit 8), moving left over the right cut
 auto enter=[&](U k,int s){ u cc=k&((1u<<14)-1),l=(k>>14)&((1u<<24)-1),r=(k>>38)&((1u<<24)-1); if(s&8)runin(cc,app(l,s),r,0,(s&7)-1); else runin(cc,l,app(r,s),N-1,(s&7)-1); };
 while((Q.size()||E.size())&&!stop&&seen.size()<MX){ if(E.size()){ auto x=E.front(); E.pop_front(); U k=x.first; int s=x.second; int sd=k>>62; bool ok=(s&8)?sd!=2:sd!=1; if(ok)enter(k,s); continue; }
  U k=Q.front(); Q.pop_front(); int sd=k>>62; u l=(k>>14)&((1u<<24)-1),r=(k>>38)&((1u<<24)-1); if(sd!=2){ wait_[l].push_back(k); u x=nextSig[l]; for(int s=8;s<16;s++)if(x>>s&1)enter(k,s); } if(sd!=1){ wait_[r].push_back(k); u x=nextSig[r]; for(int s=0;s<8;s++)if(x>>s&1)enter(k,s); } }
 long nn=0; for(u x:nextSig)nn+=__builtin_popcount(x); printf("%s N=%d K=%d %s states %zu windows %zu signals %ld\n",a[1],N,K,stop?"HALT":(Q.empty()&&E.empty())?"CLOSED":"BIG",seen.size(),win.size(),nn); }
