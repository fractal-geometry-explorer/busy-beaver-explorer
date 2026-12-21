// zc3: like zc2, but left cells remember whether the machine wrote them: 0/1 written, 2/3 = unvisited 0/1 (the zone U).
// Left grams: all-unvisited grams seeded; others learned.  usage: zc3 NL NR [MAXCONF] [-w]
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
unordered_map<uint64_t, vector<pair<int,uint64_t>>> pend[2];
unordered_set<u128,H> seen; deque<u128> Q; unordered_map<u128,u128,H> par;
uint64_t M[2];
u128 pack(int q,int a,uint64_t L,uint64_t R){return (u128)q|((u128)a<<3)|((u128)L<<5)|((u128)R<<(5+2*NW[0]));}
void unpack(u128 c,int&q,int&a,uint64_t&L,uint64_t&R){q=c&7;a=(c>>3)&3;L=(uint64_t)(c>>5)&M[0];R=(uint64_t)(c>>(5+2*NW[0]))&M[1];}
long ntrip=0; u128 cur; bool track=false;
void push(int q,int a,uint64_t L,uint64_t R){u128 c=pack(q,a,L,R); if(seen.insert(c).second){Q.push_back(c); if(track) par[c]=cur;}}
// side s, other window 'o', new state/head: when gram g on side s, config = (q,a, s==0? g:o, s==1? g:o)
void mk(int s,int q,int a,uint64_t g,uint64_t o){ if(s==0) push(q,a,g,o); else push(q,a,o,g); }
void addg(int s,uint64_t g){ if(!G[s].insert(g).second) return; uint64_t key=g&((1ULL<<(2*(NW[s]-1)))-1);
  auto it=pend[s].find(key); if(it!=pend[s].end()) for(auto&p:it->second) mk(s,p.first&7,p.first>>3,g,p.second); }
// pop near cell of side s window W (head moves toward s); need gram with near cells = W>>2
void pop(int s,int q,int a,uint64_t W,uint64_t o){
  uint64_t key=W>>2;
  if(s==1 && ((key>>(2*(NW[1]-2)))&3)==2){ uint64_t g=key|(2ULL<<(2*(NW[1]-1))); addg(1,g); mk(1,q,a,g,o); return; }
  pend[s][key].push_back({q|(a<<3),o});
  for(uint64_t x=0;x<4;x++){ uint64_t g=key|(x<<(2*(NW[s]-1))); if(G[s].count(g)) mk(s,q,a,g,o); }
}
const char* sym(int s,int v){ if(s==1) return v==2?"Z":v?"1":"0"; return v==0?"0":v==1?"1":v==2?"o":"i"; }
void show(u128 c){int q,a;uint64_t L,R;unpack(c,q,a,L,R); for(int j=NW[0]-1;j>=0;j--) printf("%s",sym(0,(L>>(2*j))&3));
  printf(" %c>%s ",'A'+q,a==2?"Z":a?"1":"0"); for(int j=0;j<NW[1];j++) printf("%s",sym(1,(R>>(2*j))&3)); printf("\n");}
int main(int argc,char**argv){
  NW[0]=atoi(argv[1]); NW[1]=atoi(argv[2]); long maxc=argc>3?atol(argv[3]):100000000; track=argc>4;
  for(int i=0;i<2;i++) M[i]=(2*NW[i]>=64)?~0ULL:((1ULL<<(2*NW[i]))-1);
  if(NW[0]+NW[1]>61||NW[0]>31||NW[1]>31){fprintf(stderr,"too wide\n");return 2;}
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=TM+7*s+3*b; if(t[2]=='-'){Nx[s][b]=-1;continue;} Wr[s][b]=t[0]-'0';Mv[s][b]=t[1]=='R'?1:-1;Nx[s][b]=t[2]-'A';}
  auto enc=[&](const string&t,size_t i){uint64_t g=0; for(int j=0;j<NW[1];j++){char c= i+j<t.size()? t[i+j]:'Z'; uint64_t v=c=='Z'?2:c-'0'; g|=v<<(2*j);} return g;};
  // left: all unvisited grams (symbols 2,3)
  for(uint64_t b=0;b<(1ULL<<NW[0]);b++){ uint64_t g=0; for(int j=0;j<NW[0];j++) g|=(2ULL|((b>>j)&1))<<(2*j); G[0].insert(g); }
  string R0="01011010101111011101111111111101111111111011010111101110110111101011011110101";
  string t=R0+"Z"; for(size_t i=1;i<t.size();i++) addg(1,enc(t,i));
  string y="1101Z"; for(size_t i=1;i<y.size();i++) addg(1,enc(y,i));
  for(auto g:vector<uint64_t>(G[0].begin(),G[0].end())) push(3,0,g,enc(t,1));
  while(!Q.empty()){
    if((long)seen.size()>maxc){printf("LIMIT configs %zu grams L %zu R %zu trips %ld\n",seen.size(),G[0].size(),G[1].size(),ntrip);return 3;}
    u128 c=Q.front(); Q.pop_front(); cur=c;
    int q,a; uint64_t L,R; unpack(c,q,a,L,R);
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
        for(auto g:cand) if(G[0].count(g)) push(3,1,g,nR);
        continue; }
      if(a==2){ fail("head reached the body outside a trip start"); return 1; }
    }
    if(Nx[q][bit]<0){ fail("HALT"); return 1; }
    int w=Wr[q][bit],nq=Nx[q][bit];
    if(Mv[q][bit]<0){ uint64_t nR=((R<<2)|w)&M[1]; addg(1,nR); int na=L&3; if(na>=2) na&=1; pop(0,nq,na,L,nR); }
    else { uint64_t nL=((L<<2)|w)&M[0]; addg(0,nL); int na=R&3; pop(1,nq,na,R,nL); }
  }
  printf("CLOSED configs %zu grams L %zu R %zu trips %ld\n",seen.size(),G[0].size(),G[1].size(),ntrip); return 0;
}
