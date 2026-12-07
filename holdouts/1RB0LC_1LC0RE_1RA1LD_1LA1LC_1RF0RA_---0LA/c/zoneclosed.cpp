// zoneclosed: a closed-set search for 1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA in which the zone's content is unknown.
//
//   zoneclosed NL NR [MAXCONF] [trace]        (environment K: cap of the two distances, default 100, at most 126)
//
// Start: the carry entry  U D> R0 Z  (Lean `cycle`), U arbitrary, R0 the 77 fixed cells of `cycle`'s end, and
// Z = (1011110101)^m 1011110110 0^inf (m >= 1), the body and the right end, kept as one symbol.  The only way onto
// the body is Lean's `trip`:  L 0 1 0 E> Z  becomes  L D> 1 1 0 1 Z  (applied whenever E has 0 1 0 on its left and
// the cells from the head to Z are whole words 1011110101); the head on Z in any other way is a failure.
// An abstract configuration: state, head cell, NL cells on the left and NR on the right (NGramCPS windows with
// learned n-grams), plus d = how many cells left of the head the machine has already visited (exact up to K) and
// e = how many cells lie between the head and Z (exact up to K).  Left cells carry a visited mark: unvisited cells
// (the untouched part of U) may hold anything, so every unvisited left n-gram is allowed; visited ones are learned.
// If the set closes without a halt or a failure, the machine never halts (given `cycle` and `trip`).
//
// Result (7 December 2026): it does not close.  Windows 4/8 to 10/20 with K = 20, 40, 100, 120 either reach a
// failure (a trip with the frontier 2 cells away, or A on the body) or pass 6-8*10^7 configurations without closing.
// The failures are not real (the real carry always reaches 44 cells deep before the head goes back to the body):
// the windows forget where in R0 and in the dense region written by the front the head is.
// Build: g++ -O2 -o zoneclosed zoneclosed.cpp        Trust level: a search tool; a CLOSED answer would need a checker.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_set>
#include <unordered_map>
#include <deque>
using namespace std;
static const char*TM="1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA";
int Wr[6][2],Mv[6][2],Nx[6][2]; int NW[2];
typedef unsigned __int128 u128;
struct H{size_t operator()(const u128&x)const{uint64_t a=(uint64_t)x,b=(uint64_t)(x>>64);return (a*0x9E3779B97F4A7C15ULL)^(b*0xC2B2AE3D27D4EB4FULL+(a>>29));}};
unordered_set<uint64_t> G[2];
unordered_map<uint64_t, vector<pair<int,uint64_t>>> pend[2]; // first: q|a<<3|d<<5
unordered_set<u128,H> seen; deque<u128> Q; unordered_map<u128,u128,H> par;
uint64_t M[2];
int K=100; const int FAR=127;
u128 pack(int q,int a,int d,int e,uint64_t L,uint64_t R){return (u128)q|((u128)a<<3)|((u128)d<<5)|((u128)e<<12)|((u128)L<<19)|((u128)R<<(19+2*NW[0]));}
void unpack(u128 c,int&q,int&a,int&d,int&e,uint64_t&L,uint64_t&R){q=c&7;a=(c>>3)&3;d=(c>>5)&127;e=(c>>12)&127;L=(uint64_t)(c>>19)&M[0];R=(uint64_t)(c>>(19+2*NW[0]))&M[1];}
long ntrip=0; u128 cur; bool track=false;
void push(int q,int a,int d,int e,uint64_t L,uint64_t R){u128 c=pack(q,a,d,e,L,R); if(seen.insert(c).second){Q.push_back(c); if(track) par[c]=cur;}}
// side s, other window 'o', new state/head: when gram g on side s, config = (q,a, s==0? g:o, s==1? g:o)
bool okfar(int s,int d,uint64_t g){ if(s==1){ int v=(g>>(2*(NW[1]-1)))&3; bool z = d!=FAR && d<NW[1]; return z ? v==2 : v!=2; } int v=(g>>(2*(NW[0]-1)))&3; bool vis = d==FAR || d>=NW[0]; return vis ? v<2 : v>=2; }
// x = (d,e) packed d|e<<7 ; side s checks its own distance
void mk(int s,int q,int a,int x,uint64_t g,uint64_t o){ int d=x&127,e=x>>7; if(!okfar(s,s==0?d:e,g)) return; if(s==0) push(q,a,d,e,g,o); else push(q,a,d,e,o,g); }
void addg(int s,uint64_t g){ if(!G[s].insert(g).second) return; uint64_t key=g&((1ULL<<(2*(NW[s]-1)))-1);
  auto it=pend[s].find(key); if(it!=pend[s].end()) for(auto&p:it->second) mk(s,p.first&7,(p.first>>3)&3,p.first>>5,g,p.second); }
// pop near cell of side s window W (head moves toward s); need gram with near cells = W>>2
void pop(int s,int q,int a,int d,uint64_t W,uint64_t o){ // d here = packed x
  uint64_t key=W>>2;
  if(s==1 && ((key>>(2*(NW[1]-2)))&3)==2){ uint64_t g=key|(2ULL<<(2*(NW[1]-1))); addg(1,g); mk(1,q,a,d,g,o); return; }
  pend[s][key].push_back({q|(a<<3)|(d<<5),o});
  for(uint64_t x=0;x<4;x++){ uint64_t g=key|(x<<(2*(NW[s]-1))); if(G[s].count(g)) mk(s,q,a,d,g,o); }
}
const char* sym(int s,int v){ if(s==1) return v==2?"Z":v?"1":"0"; return v==0?"0":v==1?"1":v==2?"o":"i"; }
void show(u128 c){int q,a,d,e;uint64_t L,R;unpack(c,q,a,d,e,L,R); printf("%3d %3d ",d,e); for(int j=NW[0]-1;j>=0;j--) printf("%s",sym(0,(L>>(2*j))&3));
  printf(" %c>%s ",'A'+q,a==2?"Z":a?"1":"0"); for(int j=0;j<NW[1];j++) printf("%s",sym(1,(R>>(2*j))&3)); printf("\n");}
int main(int argc,char**argv){
  NW[0]=atoi(argv[1]); NW[1]=atoi(argv[2]); long maxc=argc>3?atol(argv[3]):100000000; track=argc>4; if(getenv("K")) K=atoi(getenv("K"));
  for(int i=0;i<2;i++) M[i]=(2*NW[i]>=64)?~0ULL:((1ULL<<(2*NW[i]))-1);
  if(NW[0]+NW[1]>61||NW[0]>31||NW[1]>31){fprintf(stderr,"too wide\n");return 2;}
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=TM+7*s+3*b; if(t[2]=='-'){Nx[s][b]=-1;continue;} Wr[s][b]=t[0]-'0';Mv[s][b]=t[1]=='R'?1:-1;Nx[s][b]=t[2]-'A';}
  auto enc=[&](const string&t,size_t i){uint64_t g=0; for(int j=0;j<NW[1];j++){char c= i+j<t.size()? t[i+j]:'Z'; uint64_t v=c=='Z'?2:c-'0'; g|=v<<(2*j);} return g;};
  // left: all unvisited grams (symbols 2,3)
  for(uint64_t b=0;b<(1ULL<<NW[0]);b++){ uint64_t g=0; for(int j=0;j<NW[0];j++) g|=(2ULL|((b>>j)&1))<<(2*j); G[0].insert(g); }
  string R0="01011010101111011101111111111101111111111011010111101110110111101011011110101";
  string t=R0+"Z"; for(size_t i=1;i<t.size();i++) addg(1,enc(t,i));
  string y="1101Z"; for(size_t i=1;i<y.size();i++) addg(1,enc(y,i));
  for(auto g:vector<uint64_t>(G[0].begin(),G[0].end())) push(3,0,0,(int)t.size()-2,g,enc(t,1));
  while(!Q.empty()){
    if((long)seen.size()>maxc){printf("LIMIT configs %zu grams L %zu R %zu trips %ld\n",seen.size(),G[0].size(),G[1].size(),ntrip);return 3;}
    u128 c=Q.front(); Q.pop_front(); cur=c;
    int q,a,d,e; uint64_t L,R; unpack(c,q,a,d,e,L,R);
    auto fail=[&](const char*why){printf("FAIL %s  configs %zu grams L %zu R %zu trips %ld\n",why,seen.size(),G[0].size(),G[1].size(),ntrip);
      if(track){ vector<u128> ch; u128 x=c; while(par.count(x)){ch.push_back(x); x=par[x];} ch.push_back(x);
        int k=0; for(auto it=ch.rbegin();it!=ch.rend();++it,++k) if((int)ch.size()-k<=120) show(*it);} else show(c);};
    int bit = a==2? -1 : (a&1);
    bool xform=false;
    if(q==4 && a!=2){ // head + R = (1011110101)^k Z ... ?
      const char*Wd="1011110101"; int k=0; xform=true; int v=a;
      for(int j=-1;;j++){ if(j>=0) v=(R>>(2*j))&3; if(j>=NW[1]){xform=false;break;} if(v==2){ xform=(k%10==0); break;} if(v!=Wd[k%10]-'0'){xform=false;break;} k++; }
    }
    if(a==2 || xform){
      int l0=L&3,l1=(L>>2)&3,l2=(L>>4)&3;
      if(q==4 && (l0&1)==0 && (l1&1)==1 && (l2&1)==0){ ntrip++;
        uint64_t Lk=L>>6; uint64_t nR=enc(string("101Z"),0); addg(1,nR);
        // three far cells from grams: iterate
        vector<uint64_t> cand={Lk}; 
        for(int k=0;k<3;k++){ vector<uint64_t> nc; for(auto x:cand){ int pos=NW[0]-3+k; for(uint64_t v=0;v<4;v++){ uint64_t g=x|(v<<(2*pos)); nc.push_back(g);} } cand=nc; }
        int nd = d==FAR? FAR : d-3; if(nd<0){ fail("trip with frontier too close"); return 1;}
        // after the trip: head D on '1', then 101, then Z: e = 3
        for(auto g:cand) if(G[0].count(g)) { if(d==FAR){ if(okfar(0,FAR,g)) push(3,1,FAR,3,g,nR); if(okfar(0,K,g)) push(3,1,K,3,g,nR);} else if(okfar(0,nd,g)) push(3,1,nd,3,g,nR);}
        continue; }
      if(a==2){ fail("head reached the body outside a trip start"); return 1; }
    }
    if(Nx[q][bit]<0){ fail("HALT"); return 1; }
    int w=Wr[q][bit],nq=Nx[q][bit];
    if(Mv[q][bit]<0){ uint64_t nR=((R<<2)|w)&M[1]; addg(1,nR); int na=L&3; if(na>=2) na&=1;
      int ne = e==FAR? FAR : (e+1>K? FAR : e+1);
      if(d==0) pop(0,nq,na,0|(ne<<7),L,nR);
      else if(d==FAR){ pop(0,nq,na,FAR|(ne<<7),L,nR); pop(0,nq,na,K|(ne<<7),L,nR); }
      else pop(0,nq,na,(d-1)|(ne<<7),L,nR); }
    else { uint64_t nL=((L<<2)|w)&M[0]; addg(0,nL); int na=R&3; int nd = d==FAR? FAR : (d+1>K? FAR : d+1);
      if(e==0){ /* head steps onto Z */ if(na!=2){ fail("inconsistent Z"); return 1;} }
      if(e==FAR){ pop(1,nq,na,nd|(FAR<<7),R,nL); pop(1,nq,na,nd|(K<<7),R,nL); }
      else if(e==0) pop(1,nq,na,nd|(0<<7),R,nL);
      else pop(1,nq,na,nd|((e-1)<<7),R,nL); }
  }
  printf("CLOSED configs %zu grams L %zu R %zu trips %ld\n",seen.size(),G[0].size(),G[1].size(),ntrip); return 0;
}
