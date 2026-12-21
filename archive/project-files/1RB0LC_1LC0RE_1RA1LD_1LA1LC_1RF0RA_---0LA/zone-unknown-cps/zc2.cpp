// zc2: closed set for 1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA with the zone unknown and the body as one symbol.
// Tape right of the head: cells 0/1, then Z = (1011110101)^m 1011110110 0^inf for some m>=1 (the body and right end).
// Left of the head: anything (every left NL-gram allowed).  Start: U D> R0 Z (carry entry, Lean `cycle`).
// Head on Z: allowed only in state E with 0 1 0 just left of it: Lean `trip` turns  L 0 1 0 E> Z  into  L D> 1 1 0 1 Z.
// usage: zc2 NL NR [MAXCONF]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <unordered_set>
#include <unordered_map>
#include <deque>
using namespace std;
static const char*TM="1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA";
int Wr[6][2],Mv[6][2],Nx[6][2]; int NL,NR;
typedef unsigned __int128 u128;
struct H{size_t operator()(const u128&x)const{uint64_t a=(uint64_t)x,b=(uint64_t)(x>>64);return a*0x9E3779B97F4A7C15ULL^(b+0x632BE59BD9B4E019ULL+(a<<6));}};
// left window: NL bits (near first). right window: NR cells, 2 bits each (0,1,2=Z), near first.
unordered_set<uint64_t> GR; // right grams (2-bit packed, NR cells)
unordered_set<u128,H> seen; deque<u128> Q;
unordered_map<uint64_t, vector<pair<int,uint64_t>>> pendR; // key: NR-1 near cells -> (q|a<<3, L)
unordered_map<uint64_t, vector<pair<int,uint64_t>>> pendL; // not needed (left all grams)
u128 pack(int q,int a,uint64_t L,uint64_t R){return (u128)q|((u128)a<<3)|((u128)L<<5)|((u128)R<<(5+NL));}
long ntrip=0; vector<u128> parent_dummy;
void push(int q,int a,uint64_t L,uint64_t R){u128 c=pack(q,a,L,R); if(seen.insert(c).second) Q.push_back(c);}
uint64_t RM; 
void addR(uint64_t g){ if(!GR.insert(g).second) return; uint64_t key=g&((1ULL<<(2*(NR-1)))-1);
  auto it=pendR.find(key); if(it!=pendR.end()) for(auto&p:it->second) push(p.first&7,p.first>>3,p.second,g); }
// right window shift when head moves right: pop near cell, need gram g with g's near NR-1 cells == R>>2
void moveR(int nq,int na,uint64_t nL,uint64_t R){
  uint64_t key=R>>2;
  // if far known cell is Z, the next is Z too (Z absorbs)
  if(((key>>(2*(NR-2)))&3)==2){ uint64_t g=key|(2ULL<<(2*(NR-1))); addR(g); push(nq,na,nL,g); return; }
  pendR[key].push_back({nq|(na<<3),nL});
  for(uint64_t x=0;x<3;x++){ uint64_t g=key|(x<<(2*(NR-1))); if(GR.count(g)) push(nq,na,nL,g); }
}
string cell(uint64_t R,int j){int v=(R>>(2*j))&3; return v==2?"Z":to_string(v);}
int main(int argc,char**argv){
  NL=atoi(argv[1]); NR=atoi(argv[2]); long maxc=argc>3?atol(argv[3]):100000000;
  if(NR>31||5+NL+2*NR>128){fprintf(stderr,"too wide\n");return 2;}
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=TM+7*s+3*b; if(t[2]=='-'){Nx[s][b]=-1;continue;} Wr[s][b]=t[0]-'0';Mv[s][b]=t[1]=='R'?1:-1;Nx[s][b]=t[2]-'A';}
  uint64_t LM=(1ULL<<NL)-1;
  auto enc=[&](const string&t,size_t i){uint64_t g=0; for(int j=0;j<NR;j++){char c= i+j<t.size()? t[i+j]:'Z'; uint64_t v=c=='Z'?2:c-'0'; g|=v<<(2*j);} return g;};
  string R0="01011010101111011101111111111101111111111011010111101110110111101011011110101";
  string t=R0+"Z";
  for(size_t i=1;i<t.size();i++) addR(enc(t,i));
  string y="1101Z"; for(size_t i=1;i<y.size();i++) addR(enc(y,i));
  for(uint64_t L=0;L<=LM;L++) push(3,0,L,enc(t,1));
  while(!Q.empty()){
    if((long)seen.size()>maxc){printf("LIMIT configs %zu grams R %zu trips %ld\n",seen.size(),GR.size(),ntrip);return 3;}
    u128 c=Q.front(); Q.pop_front();
    int q=c&7,a=(c>>3)&3; uint64_t L=(uint64_t)(c>>5)&LM, R=(uint64_t)(c>>(5+NL))&((NR*2>=64)?~0ULL:((1ULL<<(2*NR))-1));
    auto fail=[&](const char*why){printf("FAIL %s: state %c head %s L(near first) ",why,'A'+q,a==2?"Z":to_string(a).c_str());
      for(int j=0;j<NL;j++) putchar('0'+((L>>j)&1)); printf(" R "); for(int j=0;j<NR;j++) printf("%s",cell(R,j).c_str());
      printf("  configs %zu grams R %zu trips %ld\n",seen.size(),GR.size(),ntrip);};
    if(a==2){
      if(q==4 && (L&7)==2){ ntrip++;
        uint64_t Lk=L>>3; string yy="101Z"; uint64_t nR=enc(yy,0); addR(nR);
        for(uint64_t e=0;e<8;e++) push(3,1,Lk|(e<<(NL-3)),nR);
        continue; }
      fail("head reached the body outside a trip start"); return 1;
    }
    if(Nx[q][a]<0){ fail("HALT"); return 1; }
    int w=Wr[q][a],nq=Nx[q][a];
    if(Mv[q][a]<0){ // move left: push w on right; new head = near left cell; left gets arbitrary far cell
      uint64_t nR=((R<<2)|w)&((NR*2>=64)?~0ULL:((1ULL<<(2*NR))-1)); addR(nR);
      int na=L&1; uint64_t Lk=L>>1;
      push(nq,na,Lk,nR); push(nq,na,Lk|(1ULL<<(NL-1)),nR);
    } else {
      uint64_t nL=((L<<1)|w)&LM; int na=R&3;
      moveR(nq,na,nL,R);
    }
  }
  printf("CLOSED configs %zu grams R %zu trips %ld\n",seen.size(),GR.size(),ntrip); return 0;
}
