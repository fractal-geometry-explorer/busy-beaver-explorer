// Closed tape language whose classes are behaviours, for any two-symbol machine.
//
// A stretch of tape on one side of the head is put in a class by its last K cells and by how it reacts when the head enters it: for every
// entry state in `calls`, the state the head leaves in, and (to depth D) the behaviour of what it leaves behind.  Stretches of at most X0
// cells are classes of their own.  The reaction is taken on one representative per class.  That is a guess and not part of the argument:
// every stretch has a run through the edges (class, written cell) -> class, and pops follow all edges into a class, so a set of
// configurations that is closed and has no halting read proves that the machine never halts.
//
// usage: [X0=8] [CB=20000] behaviour_ctl TM DL KL callsL DR KR callsR maxconfigs [trace]
//        behaviour_ctl 1RB0LD_1LC0RE_---1LD_1LA1LD_1RA0RE_1RA1RA 1 2 ABCDEF 1 2 ABCDEF 1e6        (PROVED, 250 configs)
//   CB: steps after which a reaction counts as "does not come back" (default 3e6).  Build: g++ -O3 -o behaviour_ctl behaviour_ctl.cpp
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef pair<int,int> P;
string M; const int HALT=6,NORET=7;
struct Side{ int T[12][3]; int D,K; vector<int> calls; vector<int> par; vector<char> ce; unordered_map<U,int> ni; vector<array<P,6>> C;
  vector<unordered_map<int,int>> sm; vector<map<vector<int>,int>> si; map<P,int> cid; vector<int> rep; vector<vector<P>> in; vector<array<int,2>> dl;
  void init(bool mir,int d,int k,string cs){ D=d;K=k; for(char x:cs)if(x!='-')calls.push_back(x-'A'); for(int i=0;i<12;i++){int s=i/2*7+i%2*3; T[i][2]=M[s+2]=='-'?-1:M[s+2]-'A'; T[i][0]=M[s]-'0';T[i][1]=(M[s+1]=='R')!=mir?1:-1;}
    sm.resize(D+1);si.resize(D+1); add(0,0); cls(0); }
  int add(int p,int a){ par.push_back(p);ce.push_back(a); array<P,6> e; e.fill({-3,0}); C.push_back(e); return par.size()-1; }
  int mk(int p,int a){ if(!p&&!a)return 0; U k=(U)p*2+a; auto it=ni.find(k); if(it!=ni.end())return it->second; int id=add(p,a); ni[k]=id; return id; }
  P call(int n0,int q0){ struct F{int n,q,u,a,q1;}; vector<F> st; static long CB=getenv("CB")?atol(getenv("CB")):3000000; long budget=CB; P ret{-1,0}; bool have=false; if(C[n0][q0].first!=-3)return C[n0][q0];
    auto push=[&](int n,int q){ st.push_back({n,q,n?par[n]:0,n?ce[n]:0,q}); }; push(n0,q0);
    while(!st.empty()){ F&f=st.back(); if(have){ if(ret.first>=6){C[f.n][f.q]=ret;st.pop_back();continue;} f.q1=ret.first;f.u=ret.second;have=false;}
      for(;;){ if(--budget<0||st.size()>100000){ for(auto&g:st)C[g.n][g.q]={NORET,0}; return {NORET,0}; }
        int*t=T[2*f.q1+f.a]; if(t[2]<0){ret={HALT,0};C[f.n][f.q]=ret;have=true;st.pop_back();break;}
        if(t[1]>0){ret={t[2],mk(f.u,t[0])};C[f.n][f.q]=ret;have=true;st.pop_back();break;}
        f.a=t[0];int nq=t[2]; if(C[f.u][nq].first!=-3){auto r=C[f.u][nq]; if(r.first>=6){ret=r;C[f.n][f.q]=ret;have=true;st.pop_back();break;} f.q1=r.first;f.u=r.second;continue;}
        int u=f.u; push(u,nq); break; } } return ret; }
  int sig(int n,int d){ if(!d)return 0; auto it=sm[d].find(n); if(it!=sm[d].end())return it->second; vector<int> r; for(int q:calls){auto o=call(n,q);r.push_back(o.first);r.push_back(o.first<6?sig(o.second,d-1):-1);} int id=si[d].emplace(r,si[d].size()).first->second; return sm[d][n]=id; }
  int cls(int n){ int w=0,m=n; for(int i=0;i<K;i++){w=2*w+(m?ce[m]:0);m=m?par[m]:0;} static int X0=getenv("X0")?atoi(getenv("X0")):0; int len=0;m=n; while(m&&len<=X0){len++;m=par[m];} P k{sig(n,D),w}; if(len<=X0)k={-1-n,0}; auto it=cid.find(k); if(it!=cid.end())return it->second; int id=rep.size();rep.push_back(n);cid[k]=id;in.push_back({});dl.push_back({-1,-1});return id;}
  string word(int c){ string s; int n=rep[c]; while(n){s+=char('0'+ce[n]);n=par[n];} return s; } // nearest first
} S[2];
int main(int c,char**v){ M=v[1]; S[0].init(false,atoi(v[2]),atoi(v[3]),v[4]); S[1].init(true,atoi(v[5]),atoi(v[6]),v[7]); size_t mx=atof(v[8]); bool tr=c>9;
  // config: (l, q, a, r): head cell a explicit
  auto key=[](int l,int q,int a,int r){return ((U)l<<32)|((U)r<<4)|(q*2+a);}; unordered_map<U,U> seen; deque<U> Q; vector<unordered_map<int,vector<U>>> dummy;
  vector<vector<array<int,3>>> wait[2]; // wait[side][class]: configs that popped this class: (other class after push, new state, -)
  U from=0; auto addc=[&](int l,int q,int a,int r){U k=key(l,q,a,r); if(seen.emplace(k,from).second)Q.push_back(k);};
  S[0].in[0].push_back({0,0});S[0].dl[0][0]=0;S[1].in[0].push_back({0,0});S[1].dl[0][0]=0; addc(0,0,0,0);
  unordered_map<U,U> wf; 
  while(!Q.empty()){ U k=Q.front();Q.pop_front(); from=k; int l=k>>32,r=(k&0xffffffffu)>>4,q=(k&15)/2,a=k&1; int*t=S[0].T[2*q+a];
    if(t[2]<0){ printf("reaches a halt: configs %zu classes %zu %zu\n",seen.size(),S[0].rep.size(),S[1].rep.size()); if(tr){ vector<U> path; for(U x=k;x;x=seen[x]){path.push_back(x); if(path.size()>4000)break;} reverse(path.begin(),path.end()); int st=max<int>(0,path.size()-60); for(size_t i=st;i<path.size();i++){U x=path[i]; string L=S[0].word(x>>32); reverse(L.begin(),L.end()); string R=S[1].word((x&0xffffffffu)>>4); printf("%s %c>%d %s\n",L.size()>90?L.substr(L.size()-90).c_str():L.c_str(),'A'+int((x&15)/2),int(x&1),R.substr(0,90).c_str()); } printf("path length %zu\n",path.size()); } return 0; }
    int s=t[1]>0?0:1; // side pushed
    int p=s==0?l:r,o=s==0?r:l; Side&A=S[s],&B=S[1-s]; int w=t[0]; int n=A.dl[p][w]; 
    if(n<0){ n=A.cls(A.mk(A.rep[p],w)); A.dl[p][w]=n; A.in[n].push_back({p,w}); auto&W=wait[s]; if((int)W.size()>n){ auto lst=W[n]; for(auto&x:lst){ from=0; // configs that popped class n on side s
            if(s==0) addc(p,x[1],w,x[0]); else addc(x[0],x[1],w,p); } } from=k; }
    // pop o from side 1-s
    auto&W=wait[1-s]; if((int)W.size()<=o)W.resize(o+1); W[o].push_back({n,t[2],0});
    for(auto&e:B.in[o]){ if(s==0) addc(n,t[2],e.second,e.first); else addc(e.first,t[2],e.second,n); }
    if(seen.size()>mx){ printf("open: configs %zu queue %zu classes %zu %zu\n",seen.size(),Q.size(),S[0].rep.size(),S[1].rep.size()); return 0; } }
  printf("PROVED: closed with %zu configs, classes %zu %zu\n",seen.size(),S[0].rep.size(),S[1].rep.size()); }
